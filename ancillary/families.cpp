// families.cpp : searches for a finite rule (Section 3 of the paper) for the involutions that avoid a set of patterns of length four.
// Compile: g++ -O2 -std=c++17 -o families families.cpp
// Usage:   ./families N 0 MAXT PATTERN PATTERN ...     prints the number of types, the largest number of groups of arbitrary size
//                                                        in a type, the number of labels for length N, and the numbers of involutions
//                                                        of length 1..N, by number of descents (integers of arbitrary size)
//          ./families 1 2 MAXT PATTERN PATTERN ...     prints the rule
//   The search stops without result if more than MAXT types or more than 9 groups occur (500 is enough for the paper).
//   With the environment variable NODES=1 the numbers chi and omega are not used, so the rule counts by length only.
//   Inverses of the patterns are added automatically.
// Format of the rule: a line  T i key at #r patterns  for each type, followed by #r lines  R a e g cond k #f forms.
//   key: one letter for each group: 1 = group of size one, A = group of arbitrary size, - = no active site (empty involution)
//   at:  chi+2*omega for the front and for each site, where a group A is represented by three sites
//   patterns: forbidden gridded patterns pattern@position.value,...  (0 = front, then the sites from left to right)
//   A line R is a term x^a y^e D(T_k(forms)) of equation (6): g = group where the arc closes (-1: fixed point or arc in the front),
//   cond = conditions on the site p of the group (one: the group has size one; p=1=n, p=1<n, p>1=n, p>1<n),
//   forms: for each group of T_k its size, as coefficients of n_1,...,n_r, p, 1.
// In the program the smallest interval 0 is the front, "del" is omega and "1" in the attribute is chi; the word "block" is used for a group.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
struct Int{vector<u64>c; // nonnegative integer of arbitrary size in base 10^18, for the numbers of involutions
  void operator+=(const Int&b){static const u64 M=1000000000000000000ull;u64 k=0;for(size_t i=0;i<max(c.size(),b.c.size())||k;i++){if(i==c.size())c.push_back(0);c[i]+=k+(i<b.c.size()?b.c[i]:0);k=c[i]>=M;if(k)c[i]-=M;}}
  string str()const{if(c.empty())return "0";string s=to_string(c.back());for(size_t i=c.size()-1;i-->0;){string z=to_string(c[i]);s+=string(18-z.size(),'0')+z;}return s;}};
struct G{int n;int p[4],v[4],r[4];}; // entries in position order; p site of position, v site of value, r rank of value
static u64 enc(const G&g){u64 x=g.n;for(int i=0;i<3;i++){x<<=14;if(i<g.n)x|=(u64)(g.p[i]<<8|g.v[i]<<2|g.r[i]);}return x;}
static G dec(u64 x){G g;g.n=x>>42;for(int i=2;i>=0;i--){int y=x&16383;x>>=14;g.p[i]=y>>8;g.v[i]=(y>>2)&63;g.r[i]=y&3;}return g;}
static G sub(const G&g,int m){G h;h.n=0;int k[4];for(int i=0;i<g.n;i++)if(m>>i&1){h.p[h.n]=g.p[i];h.v[h.n]=g.v[i];k[h.n++]=g.r[i];}for(int i=0;i<h.n;i++){h.r[i]=0;for(int j=0;j<h.n;j++)h.r[i]+=k[j]<k[i];}return h;}
static G inv(const G&g){G h;h.n=g.n;for(int i=0;i<g.n;i++){int k=g.r[i];h.p[k]=g.v[i];h.v[k]=g.p[i];h.r[k]=i;}return h;}
static vector<array<int,4>> B;static int NODES=0;
typedef unordered_set<u64> US;
struct P8{int n;int p[8],v[8],r[8];};
static bool cont(const P8&q,const US&S){int n=q.n;
  for(int a=0;a<n;a++){G h;h.n=1;h.p[0]=q.p[a];h.v[0]=q.v[a];h.r[0]=0;if(S.count(enc(h)))return true;
    for(int b=a+1;b<n;b++){h.n=2;h.p[0]=q.p[a];h.v[0]=q.v[a];h.p[1]=q.p[b];h.v[1]=q.v[b];h.r[0]=q.r[a]>q.r[b];h.r[1]=!h.r[0];if(S.count(enc(h)))return true;
      for(int c=b+1;c<n;c++){int x=q.r[a],y=q.r[b],z=q.r[c];h.n=3;h.p[2]=q.p[c];h.v[2]=q.v[c];h.r[0]=(x>y)+(x>z);h.r[1]=(y>x)+(y>z);h.r[2]=(z>x)+(z>y);if(S.count(enc(h)))return true;
        for(int d=c+1;d<n;d++){int w=q.r[d];int f[4]={(x>y)+(x>z)+(x>w)+1,(y>x)+(y>z)+(y>w)+1,(z>x)+(z>y)+(z>w)+1,(w>x)+(w>y)+(w>z)+1};for(auto&t:B)if(t[0]==f[0]&&t[1]==f[1]&&t[2]==f[2]&&t[3]==f[3])return true;}}}}
  return false;}
static bool forced(const G&g,const US&S){int n=g.n;int vr[4];for(int i=0;i<n;i++)vr[g.r[i]]=g.v[i];int cp[4],cv[4];bool ok=true;
  function<void(int,int,int)>rec=[&](int i,int j,int c){if(!ok)return;if(i==n&&j==n){int f[8];fill(f,f+8,-1);int iv[8];for(int k=0;k<n;k++)iv[cp[k]]=g.p[k];for(int k=0;k<n;k++)iv[cv[k]]=vr[k];
      for(int k=0;k<n;k++){int a=cp[k],b=cv[g.r[k]];if(f[a]!=-1&&f[a]!=b)return;if(f[b]!=-1&&f[b]!=a)return;f[a]=b;f[b]=a;}
      P8 q;q.n=c;for(int k=0;k<c;k++){q.p[k]=iv[k];q.v[k]=iv[f[k]];q.r[k]=f[k];}if(!cont(q,S))ok=false;return;}
    if(i<n&&(j==n||g.p[i]<=vr[j])){cp[i]=c;rec(i+1,j,c+1);}if(j<n&&(i==n||vr[j]<=g.p[i])){cv[j]=c;rec(i,j+1,c+1);}if(i<n&&j<n&&g.p[i]==vr[j]){cp[i]=c;cv[j]=c;rec(i+1,j+1,c+1);}};
  rec(0,0,0);return ok;}
typedef vector<u64> O;
static void closeO(O&o){sort(o.begin(),o.end());o.erase(unique(o.begin(),o.end()),o.end());
  for(;;){US S(o.begin(),o.end());O q;for(u64 x:o){G g=dec(x);int f=(1<<g.n)-1;bool bad=false;for(int m=1;m<f&&!bad;m++)if(S.count(enc(sub(g,m))))bad=true;if(!bad)q.push_back(x);}
    US T(q.begin(),q.end());set<u64>tried;O add;for(u64 x:q){G g=dec(x);int f=(1<<g.n)-1;for(int m=1;m<f;m++){G h=sub(g,m);u64 e=enc(h);if(!tried.insert(e).second)continue;if(forced(h,T))add.push_back(e);}}
    if(add.empty()){if(!getenv("NORED")){US W;for(u64 x:q)if((x>>42)<=2)W.insert(x);US V;for(u64 x:q)if((x>>42)==1)V.insert(x);O z;for(u64 x:q){int n=x>>42;if(n==3&&forced(dec(x),W))continue;if(n==2&&forced(dec(x),V))continue;z.push_back(x);}q=z;}o=q;return;}for(u64 e:add)q.push_back(e);sort(q.begin(),q.end());q.erase(unique(q.begin(),q.end()),q.end());o=q;}}
// concrete state: M gaps (0..M-1), gap 0 is the front
struct Con{int M;O o;vector<int>grp;string at;}; // at[g]='0'+chi+2*del : chi=1 if the entries on the two sides of the gap form a descent, del=1 if the gap is above the first entry
// // grp[g] group id of gap g (gap0: -1)
// insertion. type 0: fixed point; type 1: arc inside gap 0; type 2: arc to gap g. Returns false if not allowed. src = old gap of each new gap
static bool insertC(const Con&s,int type,int g,Con&t,vector<int>&src){
  // slots: (old gap, kind) kind 0 gap,1 a,2 b,3 both
  vector<pair<int,int>>L;L.push_back({0,0});if(type==0){L.push_back({0,3});L.push_back({0,0});}else{L.push_back({0,1});L.push_back({0,0});if(type==1){L.push_back({0,2});L.push_back({0,0});}}
  for(int k=1;k<s.M;k++){L.push_back({k,0});if(type==2&&k==g){L.push_back({k,2});L.push_back({k,0});}}
  int m=L.size(),A=-1,Bb=-1;for(int k=0;k<m;k++){if(L[k].second==1||L[k].second==3)A=k;if(L[k].second==2||L[k].second==3)Bb=k;}
  vector<int>id(m,-1);src.clear();int nt=0;for(int k=0;k<m;k++)if(L[k].second==0){id[k]=nt++;src.push_back(L[k].first);}
  auto act=[&](int x,int y){return x==0||y==0;}; // slot 0 is the new front gap
  bool kill=false;vector<G>ref;
  auto place=[&](int n,const int*gp,const int*gv,const int*rk,bool needcycle){ // gp/gv old gaps or -1 = any
    int pv[4];for(int q=0;q<n;q++)pv[rk[q]]=q;int pp[4],vv[4];
    function<void(int)>rv=[&](int k){if(kill)return;if(k==n){G h;h.n=0;int r[4];int used=0;for(int q=0;q<n;q++){if((pp[q]==A&&vv[q]==Bb)||(pp[q]==Bb&&vv[q]==A)){used++;continue;}h.p[h.n]=id[pp[q]];h.v[h.n]=id[vv[q]];r[h.n++]=rk[q];}
        if(needcycle&&!used)return;if(h.n==0){kill=true;return;}for(int q=0;q<h.n;q++){h.r[q]=0;for(int w=0;w<h.n;w++)h.r[q]+=r[w]<r[q];}ref.push_back(h);return;}
      int q=pv[k];int lo=k?vv[pv[k-1]]:0;if(k&&L[lo].second)lo++;
      for(int y=lo;y<m;y++){if(gv[q]>=0&&L[y].first!=gv[q])continue;bool pc=pp[q]==A||pp[q]==Bb,vc=y==A||y==Bb;if(pc!=vc)continue;if(pc){if(!((pp[q]==A&&y==Bb)||(pp[q]==Bb&&y==A)))continue;}else if(!act(pp[q],y))continue;vv[q]=y;rv(k+1);}};
    function<void(int)>rp=[&](int k){if(kill)return;if(k==n){rv(0);return;}int lo=k?pp[k-1]:0;if(k&&L[lo].second)lo++;for(int y=lo;y<m;y++){if(gp[k]>=0&&L[y].first!=gp[k])continue;pp[k]=y;rp(k+1);}};
    rp(0);};
  for(u64 x:s.o){G h=dec(x);place(h.n,h.p,h.v,h.r,false);if(kill)return false;}
  int any[4]={-1,-1,-1,-1};for(auto&b:B){int rk[4];for(int q=0;q<4;q++)rk[q]=b[q]-1;place(4,any,any,rk,true);if(kill)return false;}
  t.M=nt;t.o.clear();for(auto&h:ref){if(h.n>3)continue;t.o.push_back(enc(h));}closeO(t.o);t.at.assign(nt,'0');{auto CH=[&](int q){return (s.at[q]-'0')&1;};auto DE=[&](int q){return (s.at[q]-'0')>>1;};bool right=type==0;int seen=0;for(int q=1;q<nt;q++){int o=src[q],ch,de;if(o==0){if(type==0){ch=0;de=1;}else if(type==1){ch=q==1;de=q==1?0:1;}else{ch=DE(g);de=0;}}else{ch=CH(o);if(type==2&&o==g){seen++;ch=seen==1;de=seen==1?0:1;}else de=type==2?(o>g):1;}t.at[q]=NODES?'0':'0'+ch+2*de;}(void)right;}return true;}
// linear form over (n_0..n_{r-1}, p, 1)
typedef vector<int> LF;
struct Tm{string k;O o;string at;bool operator<(const Tm&x)const{return k!=x.k?k<x.k:at!=x.at?at<x.at:o<x.o;}};
static int UN(char c){return c=='1'?1:c-'A'+1;} // length of the unit
static int RL(char c){return c=='1'?1:3*UN(c);}
static vector<int> repOff(const string&k){vector<int>f;int c=1;for(char x:k){f.push_back(c);c+=RL(x);}f.push_back(c);return f;}
// sizes in units
static Con expandT(const Tm&T,const vector<int>&sz){Con c;auto f=repOff(T.k);int r=T.k.size();vector<int>nf(r+1);nf[0]=1;for(int i=0;i<r;i++)nf[i+1]=nf[i]+sz[i]*UN(T.k[i]);c.M=nf[r];c.grp.assign(c.M,-1);for(int i=0;i<r;i++)for(int z=nf[i];z<nf[i+1];z++)c.grp[z]=i;
  vector<int>gi(f[r],-1);for(int i=0;i<r;i++)for(int z=f[i];z<f[i+1];z++)gi[z]=i;
  set<u64>out;for(u64 x:T.o){G g=dec(x);set<pair<int,int>>u;auto un=[&](int z){int i=gi[z];return make_pair(i,(z-f[i])/UN(T.k[i]));};for(int i=0;i<g.n;i++){if(g.p[i])u.insert(un(g.p[i]));if(g.v[i])u.insert(un(g.v[i]));}
    vector<pair<int,int>>U(u.begin(),u.end());vector<int>mp(U.size());
    function<void(size_t)>rec=[&](size_t i){if(i==U.size()){G h=g;auto im=[&](int z){if(!z)return 0;auto q=un(z);int t=lower_bound(U.begin(),U.end(),q)-U.begin();int w=UN(T.k[q.first]);return nf[q.first]+mp[t]*w+(z-f[q.first])%w;};for(int q=0;q<g.n;q++){h.p[q]=im(g.p[q]);h.v[q]=im(g.v[q]);}out.insert(enc(h));return;}
      int gr=U[i].first;int lo=0;if(i&&U[i-1].first==gr)lo=mp[i-1]+1;int left=0;for(size_t j=i+1;j<U.size()&&U[j].first==gr;j++)left++;for(int z=lo;z+left<sz[gr];z++){mp[i]=z;rec(i+1);}};rec(0);}
  c.o.assign(out.begin(),out.end());c.at="0";for(int i=0;i<r;i++)for(int z=nf[i];z<nf[i+1];z++)c.at+=T.at[f[i]+(z-nf[i])%UN(T.k[i])];return c;}
static O restrictO(const O&o,const vector<int>&nw){O r;for(u64 x:o){G g=dec(x);bool in=true;for(int i=0;i<g.n;i++){if(nw[g.p[i]]<0||nw[g.v[i]]<0){in=false;break;}g.p[i]=nw[g.p[i]];g.v[i]=nw[g.v[i]];}if(in)r.push_back(enc(g));}sort(r.begin(),r.end());r.erase(unique(r.begin(),r.end()),r.end());return r;}
static bool uniform(const Con&c,const US&S,int s,int e,int w,unordered_map<u64,bool>&memo){int nu=(e-s)/w;for(int q=s+w;q<e;q++)if(c.at[q]!=c.at[q-w])return false;for(u64 x:c.o){G g=dec(x);set<int>u;for(int i=0;i<g.n;i++){for(int z:{g.p[i],g.v[i]})if(z>=s&&z<e)u.insert((z-s)/w);}if(u.empty())continue;vector<int>U(u.begin(),u.end());int k=U.size();vector<int>ch(k);
    bool ok=true;function<void(int,int)>rec=[&](int i,int lo){if(!ok)return;if(i==k){G h=g;auto im=[&](int z){if(z<s||z>=e)return z;int q=(z-s)/w;int t=lower_bound(U.begin(),U.end(),q)-U.begin();return s+ch[t]*w+(z-s)%w;};for(int q=0;q<g.n;q++){h.p[q]=im(g.p[q]);h.v[q]=im(g.v[q]);}{u64 e=enc(h);if(!S.count(e)){auto it=memo.find(e);bool fo=it!=memo.end()?it->second:(memo[e]=forced(h,S));if(!fo)ok=false;}}return;}for(int z=lo;z<nu;z++){ch[i]=z;rec(i+1,z+1);}};rec(0,0);if(!ok)return false;}
  return true;}
struct Tr{int d;int x;int to;vector<LF>f;int lo,hi;int grp;string wh;}; // grp=-1: no p; otherwise p ranges with conditions code
static map<Tm,int>ID;static vector<Tm>TS;static vector<vector<Tr>>R;static size_t MAXT=300;static int MAXG=9;
static int getT(const Tm&t){auto it=ID.find(t);if(it!=ID.end())return it->second;int k=TS.size();ID[t]=k;TS.push_back(t);R.push_back({});return k;}
static bool bad=false;
static int UMAX=1; // groups whose sites repeat with period larger than one are not used
struct Gr{char k;LF s;};
static int normalise(Con c,vector<Gr>gs,vector<LF>&sizes){
  US S0(c.o.begin(),c.o.end());vector<int>st(gs.size(),1<<30);for(int g=1;g<c.M;g++)st[c.grp[g]]=min(st[c.grp[g]],g);
  vector<int>nw(c.M,-1);int z=0;nw[0]=z++;vector<int>ng{-1};string nat="0";vector<vector<char>>alive(gs.size());for(size_t i=0;i<gs.size();i++)alive[i].assign(UN(gs[i].k),2);
  for(int g=1;g<c.M;g++){G h;h.n=1;h.p[0]=0;h.v[0]=g;h.r[0]=0;bool d=S0.count(enc(h));int k=c.grp[g];char&al=alive[k][(g-st[k])%UN(gs[k].k)];if(al!=2&&al!=(d?0:1)){bad=true;fprintf(stderr,"nonuniform death\n");return -1;}al=d?0:1;if(!d){nw[g]=z++;ng.push_back(k);nat+=c.at[g];}}
  Con d;d.at=nat;d.M=z;d.o=restrictO(c.o,nw);d.grp=ng;
  vector<Gr>h;vector<int>re(gs.size(),-1);for(size_t i=0;i<gs.size();i++){int w=0;for(char q:alive[i])w+=q==1;if(w){re[i]=h.size();Gr q=gs[i];if(q.k!='1')q.k='A'+w-1;h.push_back(q);}}for(int g=1;g<d.M;g++)d.grp[g]=re[d.grp[g]];
  bool ch=true;while(ch){ch=false;US S(d.o.begin(),d.o.end());unordered_map<u64,bool>memo;int r=h.size();vector<int>f(r+1);f[0]=1;for(int i=0;i<r;i++){f[i+1]=f[i];while(f[i+1]<d.M&&d.grp[f[i+1]]==i)f[i+1]++;}
    for(int w=1;w<=UMAX&&!ch;w++){char K='A'+w-1;for(int i=0;i<r&&!ch;i++){
        vector<int>lens;auto sing=[&](int a,int n){if(a+n>r)return false;for(int q=a;q<a+n;q++)if(h[q].k!='1')return false;return true;};
        if(h[i].k==K){if(i+1<r&&h[i+1].k==K)lens.push_back(2);if(sing(i+1,w))lens.push_back(1+w);}
        if(sing(i,w)&&i+w<r&&h[i+w].k==K)lens.push_back(w+1);
        if(sing(i,3*w))lens.push_back(3*w);
        for(int len:lens){int s=f[i],e=f[i+len];if(!uniform(d,S,s,e,w,memo))continue;
          LF q(h[i].s.size(),0);int nsing=0;for(int j=0;j<len;j++){if(h[i+j].k=='1')nsing++;else for(size_t k=0;k<q.size();k++)q[k]+=h[i+j].s[k];}q.back()+=nsing/w;
          vector<int>nx(d.M,-1);int y=0;vector<int>gg;string aa;for(int g=0;g<d.M;g++){if(g>=s+3*w&&g<e)continue;nx[g]=y++;aa+=d.at[g];int k=g?d.grp[g]:-1;if(k>=i&&k<i+len)k=i;else if(k>=i+len)k-=len-1;gg.push_back(k);}
          d.o=restrictO(d.o,nx);d.at=aa;d.M=y;d.grp=gg;h[i]={K,q};h.erase(h.begin()+i+1,h.begin()+i+len);ch=true;break;}}}}
  // canonical reduction
  {US S(d.o.begin(),d.o.end());O q=d.o;for(int k=(int)q.size()-1;k>=0;k--){u64 x=q[k];G g=dec(x);u64 y=enc(inv(g));if(y>x)continue;S.erase(x);S.erase(y);if(!forced(g,S)){S.insert(x);S.insert(y);}}O z;for(u64 x:q)if(S.count(x))z.push_back(x);d.o=z;}
  Tm t;for(auto&x:h)t.k+=x.k;t.o=d.o;t.at=d.at;sizes.clear();for(auto&x:h)sizes.push_back(x.s);if((int)t.k.size()>MAXG||d.M>40){bad=true;return -1;}return getT(t);}
static void children(int id){Tm T=TS[id];int r=T.k.size();vector<Tr>out;
  auto run=[&](const vector<int>&sz,int type,int g,int grp,int lu,int ru,const string&wh){ // group grp split as lu units, broken unit, ru units
    Con c=expandT(T,sz);Con t;vector<int>src;if(!insertC(c,type,g,t,src))return;
    vector<Gr>gs;t.grp.assign(t.M,-1);LF one(r+2,0);one[r+1]=1;vector<int>nf(r+1);nf[0]=1;for(int i=0;i<r;i++)nf[i+1]=nf[i]+sz[i]*UN(T.k[i]);
    int last=-1;for(int k=1;k<t.M;k++){int o=src[k];auto single=[&](){gs.push_back({'1',one});t.grp[k]=gs.size()-1;last=-1;};
      if(o==0){single();continue;}int gr=c.grp[o];if(T.k[gr]=='1'){single();continue;}
      int code=gr*10;LF q(r+2,0);if(gr==grp&&type==2){int un=(o-nf[gr])/UN(T.k[gr]);if(un==lu){single();continue;}if(un<lu){code+=1;q[r]=1;q[r+1]=-1;}else{code+=2;q[gr]=1;q[r]=-1;}}else q[gr]=1;
      if(code==last)t.grp[k]=gs.size()-1;else{gs.push_back({T.k[gr],q});t.grp[k]=gs.size()-1;last=code;}}
    Tr x;x.x=type==0?1:2;x.d=NODES?0:type==0?0:type==1?1:1+((c.at[g]-'0')>>1)-((c.at[g]-'0')&1);x.grp=grp;x.wh=wh;x.to=normalise(t,gs,x.f);if(bad)return;out.push_back(x);};
  vector<int>base(r);for(int i=0;i<r;i++)base[i]=T.k[i]=='1'?1:3;
  run(base,0,0,-1,0,0,"fix");if(bad)return;run(base,1,0,-1,0,0,"in0");if(bad)return;
  for(int i=0;i<r&&!bad;i++){int off=1;for(int j=0;j<i;j++)off+=base[j]*UN(T.k[j]);
    if(T.k[i]=='1')run(base,2,off,i,0,0,"one");
    else for(int l=0;l<2;l++)for(int q=0;q<2;q++)for(int o=0;o<UN(T.k[i]);o++){auto sz=base;sz[i]=(l?3:0)+1+(q?3:0);run(sz,2,off+(l?3:0)*UN(T.k[i])+o,i,l?3:0,q?3:0,string("p")+(l?">1":"=1")+(q?"<n":"=n"));if(bad)return;}}
  R[id]=out;}
int main(int c,char**v){int N=atoi(v[1]);int verb=atoi(v[2]);MAXT=atoi(v[3]);if(getenv("NODES"))NODES=1;if(getenv("UMAX"))UMAX=atoi(getenv("UMAX"));if(getenv("MAXG"))MAXG=atoi(getenv("MAXG"));for(int i=4;i<c;i++){array<int,4>q,r;for(int k=0;k<4;k++)q[k]=v[i][k]-'0';for(int k=0;k<4;k++)r[q[k]-1]=k+1;B.push_back(q);if(r!=q)B.push_back(r);}
  Tm t0;t0.at="0";getT(t0);for(size_t i=0;i<TS.size()&&!bad;i++){if(TS.size()>MAXT){bad=true;break;}children(i);}
  if(bad){printf("FAIL templates %zu maxgroups ",TS.size());size_t m=0;for(auto&t:TS)m=max(m,t.k.size());printf("%zu\n",m);if(verb)for(size_t T=0;T<TS.size();T++){printf("T%zu [%s] at=%s |O|=%zu:",T,TS[T].k.c_str(),TS[T].at.c_str(),TS[T].o.size());for(u64 x:TS[T].o){G g=dec(x);printf(" ");for(int i=0;i<g.n;i++)printf("%d",g.r[i]+1);printf("@");for(int i=0;i<g.n;i++)printf("%d.%d%s",g.p[i],g.v[i],i+1<g.n?",":"");}puts("");for(auto&x:R[T]){printf("   %d %s g%d -> T%d(",x.x,x.wh.c_str(),x.grp,x.to);puts("");}}return 1;}
  if(verb==2){printf("RULE %zu\n",TS.size());for(size_t T=0;T<TS.size();T++){printf("T %zu %s %s %zu",T,TS[T].k.size()?TS[T].k.c_str():"-",TS[T].at.c_str(),R[T].size());for(u64 x:TS[T].o){G g=dec(x);printf(" ");for(int i=0;i<g.n;i++)printf("%d",g.r[i]+1);printf("@");for(int i=0;i<g.n;i++)printf("%d.%d%s",g.p[i],g.v[i],i+1<g.n?",":"");}puts("");for(auto&x:R[T]){printf("R %d %d %d %s %d %zu",x.x,x.d,x.grp,x.wh.c_str(),x.to,x.f.size());for(auto&f:x.f){printf(" ");for(size_t k=0;k<f.size();k++)printf("%s%d",k?",":"",f[k]);}puts("");}}return 0;}
  vector<map<pair<int,vector<int>>,vector<Int>>>lev(N+3);lev[0][{0,{}}]={Int{{1}}};vector<int>dummy;vector<vector<int>>mxs(TS.size());vector<vector<Int>>a(N+1,vector<Int>(N+2));size_t last=0;
  for(int n=0;n<=N;n++){last=lev[n].size();for(auto&kv:lev[n]){for(size_t k=0;k<kv.second.size();k++)a[n][k]+=kv.second[k];int T=kv.first.first;const auto&s=kv.first.second;int r=s.size();mxs[T].resize(r,0);for(int i=0;i<r;i++)mxs[T][i]=max(mxs[T][i],s[i]);
      for(auto&x:R[T]){if(n+x.x>N)continue;int nn=x.grp>=0?s[x.grp]:1;for(int p=1;p<=nn;p++){if(x.wh[0]=='p'){bool l=p>1,q=p<nn;if(l!=(x.wh[1]=='>')||q!=(x.wh.substr(x.wh.size()-2)=="<n"))continue;}
          vector<int>u;for(auto&f:x.f){int z=f[r+1]+f[r]*p;for(int i=0;i<r;i++)z+=f[i]*s[i];u.push_back(z);}auto&t=lev[n+x.x][{x.to,u}];if(t.size()<kv.second.size()+x.d)t.resize(kv.second.size()+x.d);for(size_t k=0;k<kv.second.size();k++)t[k+x.d]+=kv.second[k];}}}lev[n].clear();}
  int nc=0;for(auto&t:TS)nc=max(nc,(int)(t.k.size()-count(t.k.begin(),t.k.end(),'1')));
  printf("OK types %zu groups of arbitrary size %d labels %zu a:",TS.size(),nc,last);for(int n=1;n<=N;n++){printf(" ");for(int k=0;k<n;k++)printf("%s%s",k?",":"",a[n][k].str().c_str());}puts("");
  if(verb)for(size_t T=0;T<TS.size();T++){printf("T%zu [%s] |O|=%zu max",T,TS[T].k.c_str(),TS[T].o.size());for(int z:mxs[T])printf(" %d",z);puts("");for(auto&x:R[T]){printf("   %d %s g%d -> T%d(",x.x,x.wh.c_str(),x.grp,x.to);int r=TS[T].k.size();for(size_t q=0;q<x.f.size();q++){auto&f=x.f[q];string z;for(int i=0;i<r;i++)if(f[i])z+=(f[i]>0&&z.size()?"+":"")+string(f[i]<0?"-":"")+"n"+to_string(i);if(f[r])z+=string(f[r]>0?(z.size()?"+":""):"-")+"p";if(f[r+1])z+=(f[r+1]>0&&z.size()?"+":"")+to_string(f[r+1]);printf("%s%s",q?", ":"",z.c_str());}puts(")");}}
}
