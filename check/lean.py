"""Rebuild the selected audits once each, in dependency order. Python 3.10+."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
AUDITS = ROOT/'verification'
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}

def check(ok, message):
    if not ok:
        raise ValueError(message)

def read(file):
    return json.loads(file.read_bytes())

def source(mod):
    check(re.fullmatch(r'v3_resume\.(Grid|audits)\.[a-zA-Z0-9_]+',mod),mod)
    return ROOT.joinpath(*mod.split('.')).with_suffix('.lean')

def project(request):
    files=sorted(p for p in AUDITS.glob('*.json') if p.stem!='sources')
    check(len(files)==11,'audit group count')
    selected=set(request) or {p.stem for p in files}
    check(selected<={p.stem for p in files},'unknown group')
    digests=read(AUDITS/'sources.json')
    for name,h in digests.items():
        check(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==h,name)
    modules={}
    tests={}
    for meta in files:
        if meta.stem not in selected:
            continue
        entry=read(meta)
        last=entry['order'][-1]
        check(last=='v3_resume.audits.'+meta.stem,last)
        for mod in entry['order']:
            p=source(mod)
            check(p.relative_to(ROOT).as_posix() in digests,mod)
            if mod in modules:
                continue
            body=p.read_text()
            for dep in re.findall(r'(?m)^(?:public )?import (v3_resume[.][A-Za-z0-9_.]+)\s*$',body):
                check(dep in modules,(mod,dep))
            modules[mod]=p
        targets=re.findall(r'(?m)^#print axioms ([A-Za-z0-9_.]+)\s*$',source(last).read_text())
        expected=entry['axioms_by_target']
        check(targets and targets==list(expected),last)
        check(set(sum(expected.values(),[]))<=ALLOWED,last)
        tests[last]=expected
    print(len(modules),'modules,',len(tests),'audits,',
          len({t for audit in tests.values() for t in audit}),'distinct targets',flush=True)
    return modules,tests

def build(modules,tests):
    env=os.environ.copy()
    for key in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LAKE_CONFIG','LAKE_PKG_URL_MAP']:
        env.pop(key,None)
    os.chdir(ROOT)
    with tempfile.TemporaryDirectory() as stage:
        env.update(LEAN_PATH=stage,NO_COLOR='1')
        def lake(*args):
            res=subprocess.run(['lake','env',*args],env=env,stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT,text=True)
            if res.returncode:
                raise RuntimeError(res.stdout)
            return res.stdout
        version=lake('lean','--version')
        print(version.strip())
        check('version 4.36.0,' in version,'unexpected toolchain')
        pinned=next(d['rev'] for d in read(ROOT/'lake-manifest.json')['packages'] if d['name']=='mathlib')
        got=subprocess.check_output(['git','-C','.lake/packages/mathlib','rev-parse','HEAD'],text=True).strip()
        check(got==pinned,'wrong Mathlib revision')
        paths=lake('printenv','LEAN_PATH').strip().split(os.pathsep)
        check(stage in paths,'missing build directory')
        for root in paths:
            if root:
                check(not (Path(root)/'v3_resume').exists(),('unexpected project cache',root))
        for mod,p in modules.items():
            out=Path(stage).joinpath(*mod.split('.')).with_suffix('.olean')
            out.parent.mkdir(parents=True,exist_ok=True)
            print('Checking',mod,flush=True)
            result=lake('lean','-DwarningAsError=true','-o',str(out),str(p.relative_to(ROOT)))
            check(out.is_file(),mod)
            if mod in tests:
                print(result,flush=True)
                for t,expected in tests[mod].items():
                    pattern=r"^'"+re.escape(t)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$"
                    hit=re.findall(pattern,result,re.M)
                    check(len(hit)==1,(t,hit))
                    actual=set(hit[0].split(', ')) if hit[0] else set()
                    check(actual==set(expected) and actual<=ALLOWED,(t,actual))
        print('Lean build and printed axiom sets agree with the recorded audits.')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan',action='store_true',help='check hashes and dependency order only')
    parser.add_argument('groups',nargs='*',help='audit stems, e.g. Parity Widths. Default is all.')
    args=parser.parse_args()
    order,assertions=project(args.groups)
    if not args.plan:
        build(order,assertions)
    else:
        print('No compiler invoked.')
