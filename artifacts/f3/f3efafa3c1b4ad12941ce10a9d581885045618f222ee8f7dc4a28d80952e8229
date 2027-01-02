// Meet-in-the-middle for shortest w=u v^-1 with #fail(w)<=B over G x G.
// Failures are unions of Aut(G)-orbits. Lossless: if all orbits of size>B must hold -> 1 block;
// otherwise the largest orbits (size s<=B) are split in floor(B/s)+1 blocks, one must be clean.
// WLOG first letter x (swap/invert generators preserves #fail). Hash hits are fully re-verified.
// usage: search group.txt Lmin Lmax [cap] [allfirst]
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef uint64_t u64; typedef uint16_t E;
int G,e,R;long B;vector<int>inv,M;struct O{long s;int g,h;};vector<O>o;
int CAP=64;bool allfirst=false;
struct Block{vector<int>r;vector<u64>T;vector<E>S;};
Block mk(vector<int>r){Block b;if((int)r.size()>CAP)r.resize(CAP);b.r=r;int n=r.size();b.T.resize(4ul*n*G);b.S.resize(4ul*n*G);
 mt19937_64 rg(12345);vector<u64>z(n*(size_t)G);for(auto&x:z)x=rg();
 for(int l=0;l<4;l++)for(int i=0;i<n;i++){int g=l&2?o[r[i]].h:o[r[i]].g;if(l&1)g=inv[g];for(int a=0;a<G;a++){int c=M[a*(size_t)G+g];b.S[(l*(size_t)n+i)*G+a]=c;b.T[(l*(size_t)n+i)*G+a]=z[i*(size_t)G+c];}}
 return b;}
// letters: 0=x 1=X 2=y 3=Y ; inverse = l^1
template<class F>void dfs(const Block&b,int len,int d,int last,u64 code,vector<vector<E>>&st,F&f){
 int n=b.r.size();const E*s=st[d].data();
 if(d==len-1){for(int l=0;l<4;l++)if(d==0||l!=(last^1)){const u64*T=&b.T[l*(size_t)n*G];u64 h=0;for(int i=0;i<n;i++,T+=G)h+=T[s[i]];f(h,code<<2|l);}return;}
 for(int l=0;l<4;l++)if(d==0||l!=(last^1)){const E*S=&b.S[l*(size_t)n*G];E*t=st[d+1].data();for(int i=0;i<n;i++,S+=G)t[i]=S[s[i]];dfs(b,len,d+1,l,code<<2|l,st,f);}
}
template<class F>void from(const Block&b,int len,vector<int>pre,F&f){ // words with given prefix
 vector<vector<E>>st(len+1,vector<E>(b.r.size(),e));int n=b.r.size();u64 c=0;int d=0;
 if((int)pre.size()>=len){fprintf(stderr,"prefix");exit(1);}
 for(int l:pre){const E*S=&b.S[l*(size_t)n*G];for(int i=0;i<n;i++,S+=G)st[d+1][i]=S[st[d][i]];d++;c=c<<2|l;}
 dfs(b,len,d,d?pre.back():-9,c,st,f);}
long fails(const vector<int>&w){long k=0;for(auto&q:o){int a=e;int L[4]={q.g,inv[q.g],q.h,inv[q.h]};for(int l:w)a=M[a*(size_t)G+L[l]];if(a!=e)k+=q.s;}return k;}
int main(int c,char**v){ifstream f(v[1]);f>>G>>e>>B>>R;inv.resize(G);for(auto&x:inv)f>>x;M.resize(G*(size_t)G);for(auto&x:M)f>>x;o.resize(R);for(auto&x:o)f>>x.s>>x.g>>x.h;
 int a=atoi(v[2]),z=atoi(v[3]);if(c>4)CAP=atoi(v[4]);if(c>5)allfirst=true;
 vector<int>must,big;long mx=0;for(auto&x:o)mx=max(mx,x.s);for(int i=0;i<R;i++){if(o[i].s>B)must.push_back(i);if(o[i].s==mx)big.push_back(i);}
 vector<Block>bl;mt19937 rg(7);
 if(must.size()){shuffle(must.begin(),must.end(),rg);bl.push_back(mk(must));}
 else{int k=B/mx+1;shuffle(big.begin(),big.end(),rg);vector<vector<int>>p(k);for(size_t i=0;i<big.size();i++)p[i%k].push_back(big[i]);for(auto&q:p)bl.push_back(mk(q));}
 printf("G=%d budget=%ld must=%zu blocks=%zu repsPerBlock=%zu\n",G,B,must.size(),bl.size(),bl[0].r.size());fflush(stdout);
 for(int L=a;L<=z;L++){auto t0=chrono::steady_clock::now();int lu=L/2,lv=(L+1)/2;map<string,long>sol;mutex mu;atomic<long>hits{0};
  if(L==1){for(int l=0;l<(allfirst?4:1);l++){long k=fails({l});if(k<=B)sol[string(1,"xXyY"[l])]=k;}}
  else for(auto&b:bl){
   vector<pair<u64,u64>>U;size_t cnt=1;for(int i=1;i<lu;i++)cnt*=3;U.reserve(cnt*(allfirst?4:1));
   auto add=[&](u64 h,u64 w){U.push_back({h,w});};
   if(lu==1){auto one=[&](u64 h,u64 w){if(allfirst||w==0)add(h,w);};from(b,1,{},one);}else for(int l=0;l<(allfirst?4:1);l++)from(b,lu,{l},add);
   sort(U.begin(),U.end());
   int bits=max(8,min(28,(int)log2((double)U.size())+1));vector<uint32_t>ix((1ul<<bits)+1);{size_t j=0;for(size_t q=0;q<=(1ul<<bits);q++){while(j<U.size()&&(U[j].first>>(64-bits))<q)j++;ix[q]=j;}}
   auto probe=[&](u64 h,u64 w){u64 q=h>>(64-bits);for(uint32_t j=ix[q];j<ix[q+1];j++)if(U[j].first==h){u64 u=U[j].second;if((u&3)==(w&3))continue;hits++;
     vector<int>W;for(int i=lu-1;i>=0;i--)W.push_back(u>>(2*i)&3);for(int i=0;i<lv;i++)W.push_back((w>>(2*i)&3)^1);long k=fails(W);if(k<=B){string s;for(int l:W)s+="xXyY"[l];lock_guard<mutex>g(mu);sol[s]=k;}}};
   if(lv<4){from(b,lv,{},probe);}
   else{vector<vector<int>>P;for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++)if(j!=(i^1)&&k!=(j^1))P.push_back({i,j,k});atomic<int>nx{0};vector<thread>T;for(int t=0;t<2;t++)T.emplace_back([&]{int i;while((i=nx++)<(int)P.size())from(b,lv,P[i],probe);});for(auto&t:T)t.join();}
  }
  double t=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  printf("L=%d solutions=%zu hits=%ld %.1fs\n",L,sol.size(),hits.load(),t);int n=0;for(auto&q:sol)if(n++<40)printf("  %s fails=%ld\n",q.first.c_str(),q.second);fflush(stdout);
  if(sol.size())break;}
}
