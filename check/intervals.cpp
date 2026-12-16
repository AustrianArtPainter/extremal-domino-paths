// Independent finite proof replayer. The prefix supplied by replay.py contains
// dimensions, target, split count, then strict predecessor values in short-side
// order. The remaining integers are the archived preorder tokens.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
namespace {
using Value = std::int64_t;
constexpr int L = 34;
constexpr Value inf = Value{1} << 52;
constexpr int edge_count = 1+2*L*L;
void require(bool ok, const char *reason) {
    if (!ok) throw std::runtime_error(reason);
}
template<class T> T number() {
    T n;
    require(bool(std::cin >> n), "truncated");
    return n;
}
// Point (x,y), orientation 0 east, 1 north. Slot zero is always unavailable.
int edge(int x,int y,int dir) { return 1+dir*L*L+x*L+y; }
struct Jump {int smaller, last;};
struct Rect {Value cap; Jump front[4], back[4]; bool point;};
struct Checker {
    int w=0,h=0,expected=0;
    Value target=0;
    Value predecessor[L][L]{};
    int id[L][L][L][L]{};
    std::vector<Rect> rules{Rect{}};
    std::vector<Value> price{0};
    std::vector<int> affected[edge_count];
    bool absent[edge_count]{true};
    std::vector<std::pair<int,Value>> undo;
    std::vector<int> code;
    std::vector<Value> actual;
    int visits=0, dual=0, depth=0, mirrors=0, leaves=0, copies=0, tight=0, copiedTight=0;
    std::int64_t work=0,changes=0;
    std::array<std::int64_t,4> boundary{}; // north, east, south, west
    Value cost(int k) const {
        const auto& rule=rules[k];
        if (rule.point) return 1;
        // The two straight steps require both edges. A zero jump points to
        // slot zero, never to a value obtained by clipping a dimension.
        auto end=[&](const Jump *a){
            auto take=[&](int p) -> Value {
                return absent[a[p].last] ? 0 : price[a[p].smaller];
            };
            Value e=take(0), n=take(1);
            Value ee=absent[a[0].last]?0:take(2);
            Value nn=absent[a[1].last]?0:take(3);
            return std::min(e+n,std::max(e+nn,n+ee));
        };
        return std::min({rule.cap,end(rule.front),end(rule.back)});
    }
    void prepare(){
        // Price every physical interval in increasing side sum. For an
        // edge, retain in that same order all intervals containing it.
        for (int p=0;p<=w+h;++p) for (int a=0;a<=w;++a) {
            int b=p-a;
            if (b<0 || b>h) continue;
            Value cap=p==w+h ? inf : predecessor[a][b];
            require(cap>0,"missing cap");
            for (int x=0;x<=w-a;++x) for (int y=0;y<=h-b;++y) {
                int r=x+a,u=y+b;
                int k=static_cast<int>(rules.size());
                id[x][y][r][u]=k;
                Rect t{};
                t.cap=cap;
                t.point=!p;
                for (int z=1;z<=2;++z) {
                    int j=2*z-2;
                    if (a>=z) {
                        t.front[j]={id[x+z][y][r][u],edge(x+z-1,y,0)};
                        t.back[j]={id[x][y][r-z][u],edge(r-z,u,0)};
                    }
                    if (b>=z) {
                        t.front[j+1]={id[x][y+z][r][u],edge(x,y+z-1,1)};
                        t.back[j+1]={id[x][y][r][u-z],edge(r,u-z,1)};
                    }
                }
                rules.push_back(t);
                price.push_back(cost(k));
                for (int i=x;i<r;++i) for (int j=y;j<=u;++j) affected[edge(i,j,0)].push_back(k);
                for (int i=x;i<=r;++i) for (int j=y;j<u;++j) affected[edge(i,j,1)].push_back(k);
            }
        }
        require(id[0][0][w][h]==int(price.size())-1,"root order");
    }
    size_t add(int e) {
        require(!absent[e],"duplicate missing edge");
        size_t mark=undo.size();
        absent[e]=true;
        work+=affected[e].size();
        for (int k : affected[e]) {
            Value z=cost(k);
            if (z!=price[k]) {
                require(z<price[k],"nonmonotone price");
                undo.emplace_back(k,price[k]);
                ++changes;
                price[k]=z;
            }
        }
        return mark;
    }
    void restore(int e,size_t mark){
        while(undo.size()>mark){
            const auto& [k,z]=undo.back();
            price[k]=z;
            undo.pop_back();
        }
        absent[e]=false;
    }
    Value visit(size_t& pos,int level,bool transpose) {
        require(pos<code.size() && level<=w*h,"bad tree depth or end");
        size_t here=pos;
        int token=code[pos++];
        require(token>=0 && token<=w*h,"invalid cell or marker");
        if (!token) {
            Value z=price.back();
            if (transpose) {
                require(actual[here]==z,"transpose mismatch");
                ++copies;
                copiedTight+=z==target;
            } else {
                actual[here]=z;
                ++leaves;
                tight+=z==target;
            }
            require(z<=target,"leaf over target");
            return z;
        }
        transpose?++dual:++visits;
        depth=std::max(depth,level);
        int x=(token-1)%w, y=(token-1)/w;
        if (transpose) std::swap(x,y);
        const int sides[]={edge(x,y+1,0),edge(x+1,y,1),edge(x,y,0),edge(x,y,1)};
        Value high=0;
        size_t pairStart=0;
        for (int i=0;i<4;++i) {
            int d=i^int(transpose), e=sides[d];
            if ((d==0 && y+1==h) || (d==1 && x+1==w) || (d==2 && !y) || (d==3 && !x)) {
                ++boundary[d];
            }
            require(pos<code.size(),"missing child");
            bool skip=code[pos]==-1;
            if (skip) {
                require(!level && token==1 && w==h && (i==1 || i==3) && !transpose,
                        "forbidden marker");
                ++mirrors;
            }
            auto mark=add(e);
            Value bound;
            if (skip) {
                // Re-execute the entire preceding branch using *physical*
                // transposed cells and edges. Require the same price at each leaf.
                size_t view=pairStart;
                bound=visit(view,level+1,true);
                require(view==pos,"bad mirror span");
                ++pos;
            } else {
                if (!(i%2)) pairStart=pos;
                bound=visit(pos,level+1,transpose);
            }
            high=std::max(high,bound);
            restore(e,mark);
        }
        return high;
    }
    void run() {
        w=number<int>(); h=number<int>(); target=number<Value>(); expected=number<int>();
        require(w>0 && w<=h && h<L && target>0 && target<inf && expected>0 && expected<=10000000,
                "bad header");
        for (int i=0;i<=w;++i) for (int j=i;j<=h;++j) {
            if (i==w && j==h) continue;
            auto z=number<Value>();
            require(z>0 && z<(inf>>1) && (!i ? z==1 : true),"bad predecessor");
            predecessor[i][j]=predecessor[j][i]=z;
        }
        for (int i=0;i<=4*expected;++i) code.push_back(number<int>());
        std::string more;
        require(!(std::cin>>more) && std::cin.eof(),"trailing data");
        actual.resize(code.size(),-1);
        prepare();
        auto initial=price;
        size_t pos=0;
        Value bound=visit(pos,0,false);
        require(pos==code.size() && visits==expected && leaves+mirrors==3*expected+1,
                "wrong tree size");
        require(leaves+copies==3*(visits+dual)+1 && bound==target && tight>0,
                "wrong root price");
        require(initial==price && undo.empty(),"rollback");
        for (int i=1;i<edge_count;++i) require(!absent[i],"missing edge after rollback");
        std::cout << w << ' ' << h << ' ' << bound << ' ' << initial.back() << ' '
                  << visits << ' ' << leaves << ' ' << tight << ' ' << depth << ' '
                  << mirrors << ' ' << dual << ' ' << copies << ' ' << copiedTight << ' '
                  << work << ' ' << changes;
        for (auto z:boundary) std::cout << ' ' << z;
        std::cout << '\n';
    }
};
}
int main(){
    try {
        static Checker check;
        check.run();
    } catch(const std::exception& ex) {
        std::cerr << ex.what() << '\n';
        return 2;
    }
}
