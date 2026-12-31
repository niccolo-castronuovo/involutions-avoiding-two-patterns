// search_states.cpp : searches for a finite system of equations for the involutions that avoid a set of patterns of length at most four
// (Section 6.3 of the paper; the operations are described in finite_systems.pdf, where a configuration is called a state).
// Compile: g++ -O2 -o search_states search_states.cpp
// Usage:   ./search_states OUTFILE [-t T] [-n N] [-one] [-fix] PATTERN PATTERN ...
//   -t T   states with more than T intervals are not used (default 5)
//   -n N   at most N states are expanded (default 5000)
//   -one   only the cycle that contains the leftmost point of the first interval is removed; otherwise the program tries the
//          leftmost, the rightmost, the highest and the lowest point of every interval
//   -fix   a state is not identified with its reverse-complement
// Inverses of the patterns are added automatically.
// Output: the number of states, then one line for each state; the first state is the class itself. A line has the form
//      m rule t=k a/d:i,j ... | pattern@cells ...
//   rule: the removed point (L leftmost, R rightmost, T highest, B lowest, followed by the index of the interval, from 0)
//   k: number of intervals;  a/d:i,j,...: a term x^a y^d Y_i Y_j ... of the equation (m terms; a term a/d: is x^a y^d)
//   pattern@cells: the forbidden gridded patterns; for each entry the interval of the position and the interval of the value
// Two states with the same patterns differ in the information on removed neighbours, which is not printed.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
struct G{int n; int p[4],v[4],r[4];}; // points in position order; p=pos interval, v=value interval, r=rank
static u64 enc(const G&g){u64 x=g.n;for(int i=0;i<4;i++){x<<=10;if(i<g.n)x|=(g.p[i]<<6)|(g.v[i]<<2)|g.r[i];}return x;}
static G dec(u64 x){G g;g.n=x>>40;for(int i=3;i>=0;i--){int y=x&1023;x>>=10;g.p[i]=y>>6;g.v[i]=(y>>2)&15;g.r[i]=y&3;}return g;}
static G sub(const G&g,int mask){G h;h.n=0;int rk[4];for(int i=0;i<g.n;i++)if(mask>>i&1){h.p[h.n]=g.p[i];h.v[h.n]=g.v[i];rk[h.n]=g.r[i];h.n++;}
  for(int i=0;i<h.n;i++){h.r[i]=0;for(int j=0;j<h.n;j++)h.r[i]+=rk[j]<rk[i];}return h;}
static G inverse(const G&g){G h;h.n=g.n;for(int i=0;i<g.n;i++){int k=g.r[i];h.p[k]=g.v[i];h.v[k]=g.p[i];h.r[k]=i;}return h;}
static G rcg(const G&g,int t){G h;h.n=g.n;for(int i=0;i<g.n;i++){int k=g.n-1-i;h.p[k]=t-1-g.p[i];h.v[k]=t-1-g.v[i];h.r[k]=g.n-1-g.r[i];}return h;}
typedef vector<u64> O;
typedef vector<int> CT; // contexts: lc[0..t-1], rc[0..t-1]; 99 = none
struct St{int t;O o;CT c;bool operator<(const St&s)const{if(t!=s.t)return t<s.t;if(o!=s.o)return o<s.o;return c<s.c;}bool operator==(const St&s)const{return t==s.t&&o==s.o&&c==s.c;}};
static bool contains_any(const G&g,const unordered_set<u64>&S,bool proper){int f=(1<<g.n)-1;for(int m=0;m<=f;m++){if(proper&&m==f)continue;if(S.count(enc(sub(g,m))))return true;}return false;}
// general pattern of up to 8 points containing obstruction
struct P8{int n;int p[8],v[8],r[8];};
static bool cont8(const P8&g,const unordered_set<u64>&S){
  int idx[4];
  for(int a=0;a<g.n;a++){ G h; 
    auto mk=[&](int k){h.n=k;for(int i=0;i<k;i++){h.p[i]=g.p[idx[i]];h.v[i]=g.v[idx[i]];h.r[i]=0;for(int j=0;j<k;j++)h.r[i]+=g.r[idx[j]]<g.r[idx[i]];}return S.count(enc(h))>0;};
    idx[0]=a;if(mk(1))return true;
    for(int b=a+1;b<g.n;b++){idx[0]=a;idx[1]=b;if(mk(2))return true;
      for(int c=b+1;c<g.n;c++){idx[2]=c;if(mk(3))return true;
        for(int d=c+1;d<g.n;d++){idx[3]=d;if(mk(4))return true;}}}}
  return false;}
// is every involution closure of g containing an obstruction from S?
static bool forced(const G&g,const unordered_set<u64>&S){
  // merge chain of positions (0..n-1) and values (by rank) with identifications
  int n=g.n; int vr[4];for(int i=0;i<n;i++)vr[g.r[i]]=g.v[i];
  int cp[4],cv[4]; // coordinate assigned
  bool ok=true;
  function<void(int,int,int)> rec=[&](int i,int j,int c){ if(!ok)return;
    if(i==n&&j==n){ // build
      int m=c; int f[8];fill(f,f+8,-1);int iv[8];
      for(int k=0;k<n;k++){iv[cp[k]]=g.p[k];} for(int k=0;k<n;k++)iv[cv[k]]=vr[k];
      for(int k=0;k<n;k++){int a=cp[k],b=cv[g.r[k]]; if(f[a]!=-1&&f[a]!=b)return; if(f[b]!=-1&&f[b]!=a)return; f[a]=b;f[b]=a;}
      P8 q;q.n=m;for(int k=0;k<m;k++){q.p[k]=iv[k];q.v[k]=iv[f[k]];q.r[k]=f[k];}
      if(!cont8(q,S))ok=false; return;}
    if(i<n&&(j==n||g.p[i]<=vr[j])){cp[i]=c;rec(i+1,j,c+1);}
    if(j<n&&(i==n||vr[j]<=g.p[i])){cv[j]=c;rec(i,j+1,c+1);}
    if(i<n&&j<n&&g.p[i]==vr[j]){cp[i]=c;cv[j]=c;rec(i+1,j+1,c+1);}
  };
  rec(0,0,0);return ok;}
static int INFER=1;static int TMAXH=14;
static bool simplify(int t,O&o){ // returns false if dead
  sort(o.begin(),o.end());o.erase(unique(o.begin(),o.end()),o.end());
  if(!o.empty()&&(o[0]>>40)==0)return false;
  for(;;){
    unordered_set<u64>S(o.begin(),o.end()); O q; for(u64 x:o)if(!contains_any(dec(x),S,true))q.push_back(x);
    if(!INFER){o=q;break;}
    unordered_set<u64>T(q.begin(),q.end()); O add; set<u64> tried;
    for(u64 x:q){G g=dec(x);int f=(1<<g.n)-1;for(int m=1;m<f;m++){G h=sub(g,m);u64 e=enc(h);if(!tried.insert(e).second)continue;if(T.count(e))continue;if(forced(h,T))add.push_back(e);}}
    if(add.empty()){o=q;
      // remove redundant longest first
      for(int k=(int)o.size()-1;k>=0;k--){ u64 x=o[k]; G g=dec(x);u64 y=enc(inverse(g)); if(g.n<2)continue; if(y>x)continue; 
        T.erase(x);T.erase(y); if(!forced(g,T)){T.insert(x);T.insert(y);} }
      O z;for(u64 x:o)if(T.count(x))z.push_back(x); o=z; break;}
    for(u64 e:add){q.push_back(e);} sort(q.begin(),q.end());o=q;
  }
  // dead rows
  vector<int>c(t,0);for(u64 x:o){if((x>>40)==1){G g=dec(x);c[g.p[0]]++;}}
  for(int i=0;i<t;i++)if(c[i]==t)return false;
  return true;}

static int NORC=0;
static St canon(int t,const O&o,const CT&c){if(NORC)return St{t,o,c};St a{t,o,c},b{t,{},CT(2*t,99)};for(u64 x:o)b.o.push_back(enc(rcg(dec(x),t)));sort(b.o.begin(),b.o.end());
  for(int i=0;i<t;i++){ if(c[i]!=99)b.c[t+(t-1-i)]=t-c[i]; if(c[t+i]!=99)b.c[t-1-i]=t-c[t+i]; } return min(a,b);}
static vector<St> factor(int t,const O&o,CT ct,int&ds){
  vector<vector<char>>e(t,vector<char>(t,1));vector<int>par(t);iota(par.begin(),par.end(),0);
  function<int(int)>f=[&](int x){return par[x]==x?x:par[x]=f(par[x]);};
  for(u64 x:o)if((x>>40)==1){G g=dec(x);e[g.p[0]][g.v[0]]=0;}
  for(int i=0;i<t;i++)for(int side=0;side<2;side++){int&c=ct[side*t+i];if(c==99)continue;int lo=0,hi=0,mx=-1;for(int j=0;j<t;j++)if(e[i][j]){if(j<c){lo++;mx=j;}else hi++;}
     if(!hi){if(side==0)ds++;c=99;}else if(!lo){if(side==1)ds++;c=99;}else c=mx+1;}
  for(int i=0;i<t;i++)for(int j=0;j<t;j++)if(e[i][j])par[f(i)]=f(j);
  for(u64 x:o)if((x>>40)>1){G g=dec(x);for(int i=0;i<g.n;i++){par[f(g.p[i])]=f(g.p[0]);par[f(g.v[i])]=f(g.p[0]);}}
  map<int,vector<int>>c;for(int i=0;i<t;i++)c[f(i)].push_back(i);
  vector<St>r;for(auto&kv:c){vector<int>id(t,-1);int T=kv.second.size();for(int k=0;k<T;k++)id[kv.second[k]]=k; O q;
    for(u64 x:o){G g=dec(x);bool in=true;for(int i=0;i<g.n;i++)if(id[g.p[i]]<0||id[g.v[i]]<0)in=false;if(!in)continue;for(int i=0;i<g.n;i++){g.p[i]=id[g.p[i]];g.v[i]=id[g.v[i]];}q.push_back(enc(g));}
    sort(q.begin(),q.end()); CT z(2*T,99);for(int k=0;k<T;k++)for(int side=0;side<2;side++){int v=ct[side*t+kv.second[k]];if(v==99)continue;int n=0;for(int u:kv.second)n+=u<v;z[side*T+k]=n;}
    r.push_back(canon(T,q,z));}
  sort(r.begin(),r.end());return r;}
struct Part{vector<St>f;int d;};
static void norm(int t,O o,CT ct,int d0,vector<Part>&out){
  if(!simplify(t,o))return;
  if(t>TMAXH){out.push_back({{St{t,o,ct}},d0});return;}
  vector<vector<char>>act(t,vector<char>(t,1));set<u64>S(o.begin(),o.end());
  for(u64 x:o)if((x>>40)==1){G g=dec(x);act[g.p[0]][g.v[0]]=0;}
  for(int i=0;i<t;i++){vector<int>c;for(int j=0;j<t;j++)if(act[i][j])c.push_back(j);int k=c.size();if(k<2)continue;
    auto before=[&](int a,int b){G h;h.n=2;h.p[0]=h.p[1]=i;h.v[0]=b;h.v[1]=a;h.r[0]=b>a;h.r[1]=a>b;return S.count(enc(h))>0;};
    for(int m=1;m<(1<<k)-1;m++){bool ok=true;for(int a=0;a<k&&ok;a++)if(m>>a&1)for(int b=0;b<k;b++)if(!(m>>b&1)&&!before(c[a],c[b])){ok=false;break;}
      if(!ok)continue;
      int junc=-1; {int mnA=99,mxA=-1,mnB=99,mxB=-1;for(int a=0;a<k;a++)if(m>>a&1){mnA=min(mnA,c[a]);mxA=max(mxA,c[a]);}else{mnB=min(mnB,c[a]);mxB=max(mxB,c[a]);} if(mxA<mnB)junc=0;else if(mxB<mnA)junc=1;}
      if(junc<0)continue;
      vector<char>inA(t,0);for(int a=0;a<k;a++)if(m>>a&1)inA[c[a]]=1;
      // new intervals: 0..i-1, i1=i, i2=i+1, rest shifted
      auto old=[&](int z){return z<=i?z:z-1;}; int T=t+1; vector<G>ref;
      for(int j=0;j<T;j++){ int q=old(j); bool A=inA[q]; if(q==i){ // diagonal
            continue;} if(!act[i][q])continue; G h;h.n=1;h.r[0]=0;h.p[0]=A?i+1:i;h.v[0]=j;ref.push_back(h);h.v[0]=h.p[0];h.p[0]=j;ref.push_back(h);}
      {G h;h.n=1;h.r[0]=0; auto ad=[&](int a,int b){h.p[0]=a;h.v[0]=b;ref.push_back(h);}; ad(i,i+1);ad(i+1,i); if(act[i][i]){if(inA[i])ad(i+1,i+1);else ad(i,i);} }
      for(u64 x:o){G g=dec(x);int n=g.n;int pv[4];for(int q=0;q<n;q++)pv[g.r[q]]=q;
        for(int cp=0;cp<=n;cp++)for(int cv=0;cv<=n;cv++){ // first cp of pos in interval i go to i1
          int np=0,nv=0;for(int q=0;q<n;q++){np+=g.p[q]==i;nv+=g.v[q]==i;} if(cp>np||cv>nv)continue; G h=g;int z=0;
          for(int q=0;q<n;q++){if(g.p[q]==i){h.p[q]=z<cp?i:i+1;z++;}else if(g.p[q]>i)h.p[q]=g.p[q]+1;} z=0;
          for(int r=0;r<n;r++){int q=pv[r];if(g.v[q]==i){h.v[q]=z<cv?i:i+1;z++;}else if(g.v[q]>i)h.v[q]=g.v[q]+1;} ref.push_back(h);}}
      for(int e=0;e<3;e++){ // 0 both nonempty,1 i1 empty,2 i2 empty
        int kill=e==0?-1:e==1?i:i+1; O z;for(G&g:ref){bool in=true;G h=g;for(int q=0;q<g.n;q++){if(g.p[q]==kill||g.v[q]==kill){in=false;break;} if(kill>=0){if(g.p[q]>kill)h.p[q]--;if(g.v[q]>kill)h.v[q]--;}}if(in)z.push_back(enc(h));}
        int nT=e==0?T:t; CT nc(2*nT,99); auto cvv=[&](int c0){if(c0==99)return 99;int c1=c0>i?c0+1:c0; if(kill>=0&&c1>kill)c1--; return c1;};
        for(int z2=0;z2<t;z2++){ if(z2==i)continue; int a=z2<i?z2:z2+1; if(kill>=0&&a>kill)a--; nc[a]=cvv(ct[z2]);nc[nT+a]=cvv(ct[t+z2]); }
        if(e==0){nc[i]=cvv(ct[i]);nc[nT+i+1]=cvv(ct[t+i]);}else{nc[i]=cvv(ct[i]);nc[nT+i]=cvv(ct[t+i]);}
        norm(nT,z,nc,d0+(e==0?junc:0),out);}
      return;}
  }
  {int ds=0;auto ff=factor(t,o,ct,ds);out.push_back({ff,d0+ds});}
}
struct Ch{int x;vector<int>c;int d=0;};
struct Rule{string name;vector<Ch>ch;};
static map<St,int>ID;static vector<St>ST;static vector<vector<Rule>>RU;static int TMAX=7;static size_t OMAX=4000;
static int getid(const St&s){auto it=ID.find(s);if(it!=ID.end())return it->second;int k=ST.size();ID[s]=k;ST.push_back(s);RU.push_back({});return k;}
// place cycle: a in interval i, b in interval j. dir 0 left,1 right,2 top,3 bottom (of column i)
static void place(const St&s,int i,int dir,Rule&R){
  int t=s.t; 
  set<u64>cells;for(u64 x:s.o)if((x>>40)==1)cells.insert(x);
  for(int j=0;j<t;j++){ {G c;c.n=1;c.p[0]=i;c.v[0]=j;c.r[0]=0;if(cells.count(enc(c)))continue;}
    int kinds=(i==j)?3:1; // 0: a==b ; 1: a<b ; 2: a>b
    for(int kd=0;kd<kinds;kd++){
      // refined line: list of slots (old interval, type) type 0 interval,1 a*,2 b*, 3 both
      vector<pair<int,int>>L; vector<int>splitgrp;
      for(int k=0;k<t;k++){
        if(k!=i&&k!=j){L.push_back({k,0});continue;}
        if(i==j){ if(kd==0){L.push_back({k,0});L.push_back({k,3});L.push_back({k,0});}
          else {L.push_back({k,0});L.push_back({k,kd==1?1:2});L.push_back({k,0});L.push_back({k,kd==1?2:1});L.push_back({k,0});}}
        else {L.push_back({k,0});L.push_back({k,k==i?1:2});L.push_back({k,0});}}
      int m=L.size();int A=-1,Bb=-1;for(int k=0;k<m;k++){if(L[k].second==1||L[k].second==3)A=k;if(L[k].second==2||L[k].second==3)Bb=k;}
      vector<char>forceE(m,0); vector<pair<int,int>>dead;
      if(dir==0){for(int k=0;k<A;k++)if(L[k].first==i&&L[k].second==0)forceE[k]=1; if(i==j&&kd==2)continue;}
      else if(dir==1){for(int k=A+1;k<m;k++)if(L[k].first==i&&L[k].second==0)forceE[k]=1; if(i==j&&kd==1)continue;}
      if(dir>=2){ // b extreme among values of column i ; if i==j, kd: point (b,a) also in column i so need a<=b (top) or a>=b(bottom)
        if(i==j){if(dir==2&&kd==2)continue;if(dir==3&&kd==1)continue;}
        for(int x=0;x<m;x++)if(L[x].first==i&&L[x].second==0)for(int y=0;y<m;y++)if(L[y].second==0&&(dir==2?y>Bb:y<Bb))dead.push_back({x,y});}
      vector<int>opt;for(int k=0;k<m;k++)if(L[k].second==0&&(L[k].first==i||L[k].first==j)&&!forceE[k])opt.push_back(k);
      // refine obstructions
      vector<G>ref; bool kill=false;
      for(u64 x:s.o){G g=dec(x);int n=g.n;int pv[4];for(int q=0;q<n;q++)pv[g.r[q]]=q; int pp[4],vv[4];
        function<void(int)>rv=[&](int k){ if(kill)return;
          if(k==n){ G h;h.n=0;int rk[4];for(int q=0;q<n;q++){if(pp[q]==A&&vv[q]==Bb)continue;if(pp[q]==Bb&&vv[q]==A)continue;h.p[h.n]=pp[q];h.v[h.n]=vv[q];rk[h.n]=g.r[q];h.n++;}
            for(int q=0;q<h.n;q++){h.r[q]=0;for(int w=0;w<h.n;w++)h.r[q]+=rk[w]<rk[q];}
            for(int q=0;q<h.n;q++)if(forceE[h.p[q]]||forceE[h.v[q]])return; if(h.n==0)kill=true; ref.push_back(h);return;}
          int q=pv[k];int lo=k?vv[pv[k-1]]:0; if(k&&L[lo].second!=0)lo++;
          for(int y=lo;y<m;y++)if(L[y].first==g.v[q]){ if((y==Bb)!=(pp[q]==A)&&A!=Bb)continue; if((y==A)!=(pp[q]==Bb))continue; if(A==Bb&&((y==A)!=(pp[q]==A)))continue; vv[q]=y;rv(k+1);}};
        function<void(int)>rp=[&](int k){ if(kill)return; if(k==n){rv(0);return;} int lo=k?pp[k-1]:0; if(k&&L[lo].second!=0)lo++;
          for(int y=lo;y<m;y++)if(L[y].first==g.p[k]){pp[k]=y;rp(k+1);}};
        rp(0); if(kill)break;}
      if(kill)continue;
      for(auto&d:dead){if(forceE[d.first]||forceE[d.second])continue;G c;c.n=1;c.p[0]=d.first;c.v[0]=d.second;c.r[0]=0;ref.push_back(c);c.p[0]=d.second;c.v[0]=d.first;ref.push_back(c);}
      for(int mask=0;mask<(1<<opt.size());mask++){ vector<int>id(m,-1);int nt=0; vector<char>em(m,0);for(int k=0;k<m;k++)if(forceE[k])em[k]=1;for(size_t k=0;k<opt.size();k++)if(mask>>k&1)em[opt[k]]=1;
        for(int k=0;k<m;k++)if(L[k].second==0&&!em[k])id[k]=nt++;
        O o;for(const G&g:ref){bool in=true;G h=g;for(int q=0;q<g.n;q++){if(id[g.p[q]]<0||id[g.v[q]]<0){in=false;break;}h.p[q]=id[g.p[q]];h.v[q]=id[g.v[q]];}if(in)o.push_back(enc(h));}
        Ch c;c.x=(A==Bb)?1:2;
        // descents and contexts, coordinates on the refined line (doubled)
        { auto oldc=[&](int z){int k=0;while(k<m&&L[k].first<z)k++;return 2*k-1;};
          vector<int>nl(m,-9999),nr(m,-9999);
          for(int k=0;k<m;){int iv=L[k].first,e=k;while(e<m&&L[e].first==iv)e++;
            int olc=s.c[iv]==99?-9999:oldc(s.c[iv]),orc=s.c[t+iv]==99?-9999:oldc(s.c[t+iv]);
            int cur=olc;bool pt=true;int last=-1;
            for(int q=k;q<e;q++){ if(L[q].second==0){if(em[q])continue; nl[q]=cur;last=q;pt=false;nr[q]=-9999;}
              else {int v=2*((L[q].second==1)?Bb:(L[q].second==2)?A:A); if(pt){if(cur!=-9999&&cur>v)c.d++;}else nr[last]=v; cur=v;pt=true;}}
            if(pt){if(cur!=-9999&&orc!=-9999&&cur>orc)c.d++;}else nr[last]=orc;
            k=e;}
          CT ct(2*nt,99);for(int k=0;k<m;k++)if(id[k]>=0){auto cv=[&](int v){if(v==-9999)return 99;int n=0;for(int u=0;u<m;u++)if(id[u]>=0&&2*u<v)n++;return n;};ct[id[k]]=cv(nl[k]);ct[nt+id[k]]=cv(nr[k]);}
        if(nt==0){R.ch.push_back(c);continue;}
        if(nt>15){R.name="BAD";return;}
        vector<Part>out;norm(nt,o,ct,c.d,out);
        for(auto&fz:out){Ch d;d.x=c.x;d.d=fz.d;for(St&z:fz.f){ if(z.t>TMAX||z.o.size()>OMAX){R.name="BAD";return;} d.c.push_back(getid(z));} R.ch.push_back(d);}}}
    }}
}
int main(int argc,char**argv){
  if(argc<3){puts("usage: search_states OUTFILE [-t T] [-n N] [-one] [-fix] PATTERN ...");return 1;}
  string out=argv[1];int limit=5000,dirs=4,imax=99,first=2;TMAX=5;
  for(;first<argc&&argv[first][0]=='-';first++){string a=argv[first];if(a=="-one"){dirs=1;imax=1;}else if(a=="-fix")NORC=1;else if(a=="-t")TMAX=atoi(argv[++first]);else if(a=="-n")limit=atoi(argv[++first]);}
  O o;for(int k=first;k<argc;k++){G g;g.n=strlen(argv[k]);for(int i=0;i<g.n;i++){g.p[i]=g.v[i]=0;g.r[i]=argv[k][i]-'1';}o.push_back(enc(g));o.push_back(enc(inverse(g)));}
  simplify(1,o);int root=getid(canon(1,o,CT(2,99)));
  // explore: priority by (t, size)
  set<tuple<int,int,int>>Q;Q.insert({1,(int)o.size(),root});vector<char>ex;int done=0;
  auto check=[&]()->bool{int n=ST.size();vector<char>g(n,0);for(int i=0;i<n;i++)g[i]=i<(int)ex.size()&&ex[i];
    bool ch=true;while(ch){ch=false;for(int i=0;i<n;i++)if(g[i]){bool any=false;for(auto&r:RU[i]){bool a=true;for(auto&c:r.ch){for(int z:c.c)if(!g[z]){a=false;break;}if(!a)break;}if(a){any=true;break;}}if(!any){g[i]=0;ch=true;}}}
    if(!g[root])return false;
    // extract: choose greedily rule minimizing new states
    vector<int>sel(n,-1);vector<int>q{root};vector<char>seen(n,0);seen[root]=1;
    for(size_t h=0;h<q.size();h++){int s=q[h];int best=-1;long bc=1e18;for(size_t r=0;r<RU[s].size();r++){bool a=true;set<int>nw;long tt=0;for(auto&c:RU[s][r].ch)for(int z:c.c){if(!g[z]){a=false;break;}if(!seen[z]&&nw.insert(z).second)tt+=1+ST[z].t*ST[z].t*2;}if(!a)continue;if(tt<bc){bc=tt;best=r;}}
      sel[s]=best;for(auto&c:RU[s][best].ch)for(int z:c.c)if(!seen[z]){seen[z]=1;q.push_back(z);}}
    map<int,int>re;for(size_t k=0;k<q.size();k++)re[q[k]]=k;
    FILE*f=fopen(out.c_str(),"w");fprintf(f,"%zu\n",q.size());for(int s:q){Rule&r=RU[s][sel[s]];fprintf(f,"%zu %s t=%d",r.ch.size(),r.name.c_str(),ST[s].t);for(auto&c:r.ch){fprintf(f," %d/%d:",c.x,c.d);for(size_t k=0;k<c.c.size();k++)fprintf(f,"%s%d",k?",":"",re[c.c[k]]);}fprintf(f," |");for(u64 x:ST[s].o){G g=dec(x);fprintf(f," ");for(int i=0;i<g.n;i++)fprintf(f,"%d",g.r[i]+1);fprintf(f,"@");for(int i=0;i<g.n;i++)fprintf(f,"%x%x",g.p[i],g.v[i]);}fprintf(f,"\n");}fclose(f);
    printf("finite system with %zu states (%d expanded, %zu seen)\n",q.size(),done,ST.size());return true;};
  int nxt=50;
  while(!Q.empty()&&done<limit){auto it=Q.begin();int s=get<2>(*it);Q.erase(it);St cur=ST[s];size_t before=ST.size();
    if((int)ex.size()<(int)ST.size())ex.resize(ST.size(),0); if(ex[s])continue;ex[s]=1;done++;
    vector<Rule>rs;for(int i=0;i<min(cur.t,imax);i++)for(int d=0;d<dirs;d++){Rule r;r.name=string(1,"LRTB"[d])+to_string(i);place(cur,i,d,r);if(r.name!="BAD")rs.push_back(r);}
    RU[s]=rs;for(size_t k=before;k<ST.size();k++)Q.insert(make_tuple(ST[k].t,(int)ST[k].o.size(),(int)k));
    if(done>=nxt){ex.resize(ST.size(),0);if(check())return 0;nxt=done*3/2;}
  }
  ex.resize(ST.size(),0);if(check())return 0;printf("no finite system found: %d states expanded, %zu states seen\n",done,ST.size());return 2;
}
