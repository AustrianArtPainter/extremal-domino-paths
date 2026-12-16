# Release change: remove the two-hour timeout to allow stock Widths export.
"""Clean local builds, transitive axiom audit, kernel replay and negative controls.

Use the pinned root Lake environment. No changes to the root project's sources,
build targets, or the prior archive. Only the dependency cache is reused.
"""
from pathlib import Path
import datetime as dt
import collections
import hashlib
import json
import os
import re
import shlex
import subprocess
import sys

if not __debug__ or sys.flags.optimize:
    raise SystemExit('Refusing optimized Python because it disables proof-audit assertions.')

HERE = Path(__file__).resolve().parents[1]
BASE = HERE.parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
CHECKS = ['leanchecker','leanchecker-paranoid','lean4lean','con-leche','con-ron','nanoda_bin']
def now():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec='milliseconds')
def digest(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()
def write(p, obj):
    p.write_text(json.dumps(obj, ensure_ascii=False, indent=2)+'\n')
def rel(p):
    return str(p.relative_to(BASE))
def modules(name):
    ordered = {}
    def visit(mod):
        if mod in ordered:
            return
        src = BASE.joinpath(*mod.split('.')).with_suffix('.lean')
        assert src.resolve().is_relative_to(HERE)
        body = src.read_text()
        for m in re.findall(r'(?m)^(?:public )?import (v3_resume[.][A-Za-z0-9_.]+)\s*$', body):
            visit(m)
        ordered[mod] = src
    visit(name)
    return ordered

def verify(group):
    assert re.fullmatch('[A-Za-z0-9_]+', group) and __debug__
    main = 'v3_resume.audits.'+group
    order = modules(main)
    targets = re.findall(r'(?m)^#print axioms ([A-Za-z0-9_.]+)\s*$', order[main].read_text())
    assert targets and len(set(targets)) == len(targets)
    stamp = group+'-'+dt.datetime.now(dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ')
    logs = HERE/'logs'/stamp
    stage = HERE/'.work'/stamp
    logs.mkdir(parents=True)
    stage.mkdir(parents=True)
    os.chdir(BASE)
    env = os.environ.copy()
    for key in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LAKE_CONFIG','LAKE_PKG_URL_MAP']:
        env.pop(key, None)
    env.update(PATH=str(Path.home()/'.elan/bin')+os.pathsep+env['PATH'],
               NO_COLOR='1', LEAN_PATH=str(stage))
    print(now(), 'New build', logs, flush=True)
    def run(label, cmd, dest=None, bad=False):
        args = list(map(str,cmd))
        log = logs/(label+'.log')
        record = dict(id=label, utc=now(), cmd=args, cwd=str(BASE), LEAN_PATH=str(stage),
                      log=log.name, expected='reject' if bad else 'accept')
        print(record['utc'],label,shlex.join(args)[:250],flush=True)
        with log.open('wb') as stream:
            if dest:
                with dest.open('wb') as fp:
                    p = subprocess.run(args,env=env,stdout=fp,stderr=stream,timeout=None)
            else:
                p = subprocess.run(args,env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=None)
        text = log.read_text(errors='replace')
        record.update(ended=now(),status=p.returncode,log_sha256=digest(log))
        if dest:
            record.update(artifact=rel(dest),size=dest.stat().st_size,sha256=digest(dest))
        if bad:
            ok = (p.returncode != 0 and
                  (targets[0].split('.')[-1] in text or 'self.def_eq' in text) and
                  bool(re.search('type|mismatch|not def[ _.-]?eq|expected|incorrect|self[.]def_eq', text, re.I)))
        else:
            ok = p.returncode == 0
        record['ok'] = ok
        with (logs/'commands.jsonl').open('a') as fp:
            print(json.dumps(record,ensure_ascii=False),file=fp)
        if not ok:
            raise RuntimeError((label,p.returncode,text[-2200:]))
        return text
    sources = {rel(p):digest(p) for p in [*order.values(),Path(__file__).resolve(),
                   BASE/'lean-toolchain',BASE/'lakefile.toml',BASE/'lake-manifest.json']}
    write(logs/'sources.json',sources)
    versions = dict(utc=now(),python=sys.version,system=run('host',['uname','-smr']).strip(),
        lean=run('lean',['lean','--version']).strip(),lake=run('lake',['lake','--version']).strip(),
        mathlib=run('mathlib',['git','-C','.lake/packages/mathlib','rev-parse','HEAD']).strip())
    assert versions['mathlib']==next(p['rev'] for p in json.loads((BASE/'lake-manifest.json').read_text())['packages'] if p['name']=='mathlib')
    binpath = Path(run('prefix',['lean','--print-prefix']).strip())/'bin'
    versions['tools']={n:digest(binpath/n) for n in ['lean','lake','leanexport',*CHECKS]}
    write(logs/'versions.json',versions)
    paths=run('path',['lake','env','printenv','LEAN_PATH']).strip().split(os.pathsep)
    assert str(stage) in paths
    assert not list(stage.rglob('*.olean'))
    for path in paths:
        if path:
            assert not (Path(path)/'v3_resume').exists(), path
    for mod, path in order.items():
        obj=stage.joinpath(*mod.split('.')).with_suffix('.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        result=run('build-'+mod,['lake','env','lean','-DwarningAsError=true','-o',obj,rel(path)])
        assert obj.is_file()
    deps = {}
    for t in targets:
        matches=re.findall(r"^'"+re.escape(t)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",result,re.M)
        assert len(matches)==1, (t,matches)
        deps[t]=matches[0].split(', ') if matches[0] else []
        assert set(deps[t])<=ALLOWED, deps[t]
    write(logs/'axioms.json',deps)
    write(logs/'objects.json',{str(p.relative_to(stage)):digest(p) for p in stage.rglob('*.olean*')})
    cert=stage/'valid.ndjson'
    bad=stage/'negative.ndjson'
    run('export',['lake','env',binpath/'leanexport',main,'--',*targets],dest=cert)
    names={0:''}
    seen=set()
    ax=set()
    counts=collections.Counter()
    mutation=None
    with cert.open('rb') as src,bad.open('wb') as dst:
        for i,line in enumerate(src,1):
            d=json.loads(line)
            counts[next(iter(d))]+=1
            if 'in' in d and 'str' in d:
                n=d['str']
                names[d['in']]=(names.get(n['pre'],'')+'.'+n['str']).strip('.')
            if 'axiom' in d:
                ax.add(names[d['axiom']['name']])
            if 'thm' in d:
                th=d['thm']
                key=names.get(th['name'])
                if key in deps:
                    assert key not in seen
                    seen.add(key)
                if key==targets[0]:
                    assert not mutation and th['value']!=th['type']
                    mutation=dict(line=i,target=key,original=th['value'],invalid=th['type'])
                    th['value']=th['type']
                    line=json.dumps(d,ensure_ascii=False,separators=(',',':')).encode()+b'\n'
            dst.write(line)
    assert mutation and seen==set(targets)
    assert ax<=ALLOWED and ax==set(sum(deps.values(),[])), ax
    info=dict(sha256=digest(cert),bytes=cert.stat().st_size,targets=targets,
              axioms=sorted(ax),negative_sha256=digest(bad),mutation=mutation,rows=counts)
    write(logs/'export.json',info)
    for invalid,inp in [(False,cert),(True,bad)]:
        cfg = logs/(inp.stem+'-nanoda.json')
        write(cfg,dict(use_stdin=False,export_file_path=str(inp),permitted_axioms=sorted(ALLOWED),
            unpermitted_axiom_hard_error=True,num_threads=4,nat_extension=True,string_extension=True))
        for name in CHECKS:
            args={'leanchecker':['--from-export',inp],'leanchecker-paranoid':['--from-export',inp],
                  'lean4lean':['--import',inp],'nanoda_bin':[cfg]}.get(name,[inp])
            run(('reject-' if invalid else 'accept-')+name, [binpath/name,*args], bad=invalid)
    assert digest(cert)==info['sha256'] and digest(bad)==info['negative_sha256']
    run('fresh',['lake','env',binpath/'leanchecker','--fresh','--verbose',main])
    assert all(digest(BASE/path)==value for path,value in sources.items())
    write(logs/'pass.json',dict(verified_utc=now(),group=group,targets=targets,sha256=info['sha256'],
          audit=digest(logs/'commands.jsonl'),build_order=list(order),accepted_and_rejected_control=CHECKS))
    print(now(),'PASS',logs,flush=True)

if __name__ == '__main__':
    verify(sys.argv[1])
