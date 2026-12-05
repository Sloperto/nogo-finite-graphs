// Verify a 4 x 4 White strategy. C++17, standard library only.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Board = std::array<int, 16>; // row-major, a1 first
constexpr int black = 1, white = 2;
using Key = std::uint32_t;
std::array<std::vector<int>,16> neighbours;
std::array<std::array<int,16>,8> transforms;
struct Entry { int move, leaf; };
std::map<Key,Entry> entries;
std::set<Key> used;
std::unordered_map<Key,bool> endgame_cache;
std::map<std::pair<Key,int>,bool> mirror_cache;
std::array<int,8> rank_counts{};
int direct_leaves=0, mirror_leaves=0, branch_rows=0, child_leaves=0;

void require(bool condition,const std::string& msg) {
    if (!condition) throw std::runtime_error(msg);
}
Key encode(const Board& b) {
    Key result=0;
    for (int i=15;i>=0;--i) result=3*result+b[i];
    return result;
}
Board canonical(const Board& b) {
    Board result=b; Key best=encode(b);
    for (const auto& transform:transforms) {
        Board other{};
        for (int i=0;i<16;i++) other[transform[i]]=b[i];
        Key code=encode(other);
        if (code<best) {result=other; best=code;}
    }
    return result;
}
bool valid(const Board& b) {
    std::array<bool,16> seen{};
    for (int i=0;i<16;i++) if (b[i] && !seen[i]) {
        bool liberty=false; std::array<int,16> queue{};
        int front=0,back=0; queue[back++]=i; seen[i]=true;
        while(front<back) {
            for (int j:neighbours[queue[front++]]) {
                if (!b[j]) liberty=true;
                if (b[j]==b[i] && !seen[j]) {seen[j]=true; queue[back++]=j;}
            }
        }
        if (!liberty) return false;
    }
    return true;
}
bool legal(Board b,int i,int colour) {
    if (b[i]) return false;
    b[i]=colour;
    return valid(b);
}
int active(const Board& b) {
    int n=0;
    for (int i=0;i<16;i++) n+=legal(b,i,black)||legal(b,i,white);
    return n;
}
bool mover_wins(Board b,int colour) {
    const Key code=2*encode(b)+(colour==black);
    auto it=endgame_cache.find(code);
    if (it!=endgame_cache.end()) return it->second;
    for (int i=0;i<16;i++) if (legal(b,i,colour)) {
        b[i]=colour;
        if (!mover_wins(b,3-colour)) return endgame_cache[code]=true;
        b[i]=0;
    }
    return endgame_cache[code]=false;
}
bool cross_check=false;
// Compress the current active points to bits 0..n-1. Use all exposed groups
// to build support graphs, and store only blockers of size at most four.
struct Signature {
    int n=0;
    int safe[3]{};
    int adj[3][8]{};
    std::vector<int> blockers[3];
};
int number_of_bits(int x) { int n=0; for (;x;x&=x-1) ++n; return n; }
Signature signature(const Board& board) {
    Signature sig;
    std::array<int,16> bits{};
    for (int i=0;i<16;++i) if (legal(board,i,black)||legal(board,i,white)) {
        require(sig.n<8,"outside endgame domain");
        bits[i]=1<<sig.n++;
    }
    for (int i=0;i<16;++i) if (bits[i]) {
        int k=number_of_bits(bits[i]-1);
        for (int j:neighbours[i]) {
            for (int c:{black,white}) {
                sig.adj[c][k]|=bits[j];
                if (!board[j]&&!bits[j]) sig.safe[c]|=bits[i];
            }
        }
    }
    std::array<bool,16> seen{};
    for (int i=0;i<16;++i) if (board[i]&&!seen[i]) {
        int c=board[i], liberties=0;
        bool anchored=false;
        std::vector<int> group{i}; seen[i]=true;
        for (size_t next=0;next<group.size();++next) {
            for (int j:neighbours[group[next]]) {
                if (!board[j]) {liberties|=bits[j]; anchored|=!bits[j];}
                if (board[j]==c&&!seen[j]) {seen[j]=true; group.push_back(j);}
            }
        }
        if (anchored) sig.safe[c]|=liberties;
        else {
            require(liberties!=0,"invalid initial endgame board");
            if (number_of_bits(liberties)<=4) sig.blockers[c].push_back(liberties);
            for (int j=0;j<sig.n;++j) if (liberties&(1<<j)) sig.adj[c][j]|=liberties^(1<<j);
        }
    }
    return sig;
}
bool allowed(const Signature& s,int b,int w) {
    int vacant=((1<<s.n)-1)^(b|w);
    for (int c:{black,white}) {
        int own=c==black?b:w,other=c==black?w:b;
        for (int blocker:s.blockers[c]) if ((blocker&other)==blocker) return false;
        // Each support component of a colour must reach a safe point or
        // have a vacant neighbour in that colour's support graph.
        int todo=own;
        while(todo) {
            int frontier=todo&-todo, component=0, neighbours_of_group=0;
            while(frontier) {
                component|=frontier;
                for (int j=0;j<s.n;++j) if (frontier&(1<<j)) neighbours_of_group|=s.adj[c][j];
                frontier=own&neighbours_of_group&~component;
            }
            if (!(component&s.safe[c]) && !(neighbours_of_group&vacant)) return false;
            todo&=~component;
        }
    }
    return true;
}
bool bounded_leaf(const Board& source,int first) {
    const Signature s=signature(source);
    std::array<int,8> powers{}; int size=1;
    for (int i=0;i<s.n;++i) {powers[i]=size;size*=3;}
    // Enumerate balanced patterns in descending ternary order. Every child
    // has a larger code. Corollary 3.15 gives this recurrence at all levels.
    std::vector<bool> losing(size,false);
    for (int code=size-1;code>=0;--code) {
        int b=0,w=0,ternary=code;
        for (int i=0;i<s.n;++i) {
            int digit=ternary%3; ternary/=3;
            if (digit==black) b|=1<<i;
            if (digit==white) w|=1<<i;
        }
        int delta=number_of_bits(b)-number_of_bits(w);
        if (delta!=0 && delta!=(first==black?1:-1)) continue;
        if (!allowed(s,b,w)) continue;
        int mover=delta==0?first:3-first;
        losing[code]=true;
        for (int i=0;i<s.n;++i) if (!((b|w)&(1<<i)) && losing[code+mover*powers[i]]) {
            losing[code]=false;
            break;
        }
    }
    bool wins=!losing[0];
    if (cross_check) require(wins==mover_wins(source,first),"endgame evaluators disagree");
    return wins;
}

bool guaranteed_mirror(Board b,int t) {
    const auto key=std::make_pair(encode(b),t);
    auto it=mirror_cache.find(key);
    if (it!=mirror_cache.end()) return it->second;
    for (int i=0;i<16;i++) {
        require(!b[i] ? !b[transforms[t][i]] : b[i]+b[transforms[t][i]]==3,"mirror asymmetry");
    }
    for (int i=0;i<16;i++) if (legal(b,i,black)) {
        b[i]=black;
        int reply=transforms[t][i];
        if (!legal(b,reply,white)) return mirror_cache[key]=false;
        b[reply]=white;
        if (!guaranteed_mirror(b,t)) return mirror_cache[key]=false;
        b[i]=b[reply]=0;
    }
    return mirror_cache[key]=true;
}
void check_node(Board b) {
    b=canonical(b);
    Key code=encode(b);
    if (!used.insert(code).second) return;
    auto it=entries.find(code);
    require(it!=entries.end(),"missing White decision");
    auto [move,leaf]=it->second;
    int rank=16-std::count(b.begin(),b.end(),0);
    require(rank<8 && rank%2==1,"White decision rank");
    ++rank_counts[rank];
    require(legal(b,move,white),"illegal White decision");
    b[move]=white;
    if (leaf==1) {
        require(active(b)<=8 && !bounded_leaf(b,black),"false endgame leaf");
        ++direct_leaves;
    } else if (leaf) {
        require((leaf==12 || leaf==14 || leaf==16) && guaranteed_mirror(b,leaf-10),"false mirror leaf");
        ++mirror_leaves;
    } else {
        ++branch_rows;
        for (int i=0;i<16;i++) if (legal(b,i,black)) {
            b[i]=black;
            if (active(b)<=8) {
                require(bounded_leaf(b,white),"false endgame leaf after Black reply");
                ++child_leaves;
            } else check_node(b);
            b[i]=0;
        }
    }
}
int main(int argc,char**argv) {
    try {
        require(argc==2 || (argc==3 && std::string(argv[2])=="--cross-check"),"supply witness [--cross-check]");
        cross_check=(argc==3);
        for (int i=0;i<16;i++) {
            for (int j=0;j<16;j++) if (std::abs(i%4-j%4)+std::abs(i/4-j/4)==1) neighbours[i].push_back(j);
            for (int t=0;t<8;t++) {
                int x=i%4,y=i/4;
                if (t&4) x=3-x;
                for (int k=0;k<(t&3);k++) {int xx=x; x=3-y; y=xx;}
                transforms[t][i]=y*4+x;
            }
        }
        std::ifstream input(argv[1]); require(bool(input),"open witness");
        int b,w,p,leaf;
        while(input>>b) {
            require(bool(input>>w>>p>>leaf),"incomplete row");
            require(b>=0 && b<=65535 && w>=0 && w<=65535 && !(b&w) && p>=0 && p<16,"bad field");
            Board board{};
            for (int i=0;i<16;i++) board[i]=(b>>i&1) ? black : ((w>>i&1) ? white : 0);
            require(board==canonical(board),"noncanonical row");
            require(entries.emplace(encode(board),Entry{p,leaf}).second,"duplicate row");
        }
        require(input.eof(),"unexpected input");
        for (int i=0;i<16;i++) {Board board{};board[i]=black;check_node(board);}
        require(used.size()==entries.size(),"unreached row");
        std::cout<<"Verified "<<used.size()<<" reachable White decision rows.\nCounts at ranks 1, 3, 5, 7:";
        for (int r:{1,3,5,7}) std::cout<<' '<<rank_counts[r];
        std::cout<<"\nAfter White: "<<direct_leaves<<" endgame leaves, "<<mirror_leaves<<" mirror leaves, "<<branch_rows<<" branching rows.\n";
        std::cout<<"After Black: "<<child_leaves<<" edges to endgame leaves.\n";
    } catch (const std::exception& e) { std::cerr<<e.what()<<'\n';return 1; }
}
