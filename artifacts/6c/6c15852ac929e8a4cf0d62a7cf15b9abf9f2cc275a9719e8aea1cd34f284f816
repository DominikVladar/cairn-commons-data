// Independent check, no code shared with search.cpp, no symmetry reduction, no orbit file.
// Lower bound for SL_3(2): a word failing at one generating pair fails on its whole Aut-orbit (336 > 282),
// so an approximate law vanishes on ALL generating pairs. If a law of length <=2m+1 existed, two distinct
// reduced words of lengths <=m+1 and <=m would agree on them. We evaluate every reduced word on K generating
// pairs (3x3 matrices over F_2, as 9-bit masks) and test that all 64-bit fingerprints are distinct.
// Distinct fingerprints => distinct values, so a clean run is a proof.
#include <bits/stdc++.h>
using namespace std;typedef uint64_t u64;
int mulm(int a,int b){int r=0;for(int i=0;i<3;i++)for(int j=0;j<3;j++){int s=0;for(int k=0;k<3;k++)s^=(a>>(3*i+k)&1)&(b>>(3*k+j)&1);r|=s<<(3*i+j);}return r;}
const int I=1|16|256;int K;vector<array<int,4>>P;vector<u64>H;vector<int>tab; // tab[l][k][m]
int m;vector<u64>A,Bv;
int st[40][128];
void go(int d,int last,int maxd){u64 h=0;for(int k=0;k<K;k++)h+=H[k*512+st[d][k]];
 if(d<=m)A.push_back(h);else Bv.push_back(h);
 if(d==maxd)return;for(int l=0;l<4;l++)if(d==0||l!=3-last){for(int k=0;k<K;k++)st[d+1][k]=tab[(l*K+k)*512+st[d][k]];go(d+1,l,maxd);}}
int main(int c,char**v){m=atoi(v[1]);int mx=atoi(v[2]);K=atoi(v[3]);mt19937_64 r(atoi(v[4]));
 vector<int>els;for(int a=0;a<512;a++){int o=a;for(int i=0;i<200&&o!=I;i++)o=mulm(o,a);if(o==I)els.push_back(a);}
 printf("group order %zu\n",els.size());auto invm=[&](int a){for(int b:els)if(mulm(a,b)==I)return b;return -1;};
 while((int)P.size()<K){int a=els[r()%els.size()],b=els[r()%els.size()];set<int>s{I};vector<int>q{I};for(size_t i=0;i<q.size();i++)for(int g:{a,b}){int t=mulm(q[i],g);if(s.insert(t).second)q.push_back(t);}if(s.size()==168)P.push_back({a,b,invm(b),invm(a)});} // letters x,y,Y,X : inverse = 3-l
 H.resize(K*512);for(auto&x:H)x=r();tab.resize(4*K*512);for(int l=0;l<4;l++)for(int k=0;k<K;k++)for(int a=0;a<512;a++)tab[(l*K+k)*512+a]=mulm(a,P[k][l]);
 for(int k=0;k<K;k++)st[0][k]=I;
 size_t na=1,p=4;for(int i=1;i<=m;i++,p*=3)na+=p;A.reserve(na);if(mx>m)Bv.reserve(p);
 go(0,-9,mx);printf("words len<=%d: %zu, len %d: %zu\n",m,A.size(),mx,Bv.size());
 sort(A.begin(),A.end());sort(Bv.begin(),Bv.end());
 size_t d1=0,d2=0;for(size_t i=1;i<A.size();i++)d1+=A[i]==A[i-1];size_t j=0;for(u64 x:Bv){while(j<A.size()&&A[j]<x)j++;d2+=j<A.size()&&A[j]==x;}
 printf("coincidences within len<=%d: %zu ; len %d vs len<=%d: %zu\n",m,d1,mx,m,d2);}
