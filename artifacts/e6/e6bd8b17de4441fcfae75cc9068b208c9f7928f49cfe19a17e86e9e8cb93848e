// Exhaustive search of "bad" abstract order types for (s,t): every partition A|B admits covers
// A=A1..As, B=B1..Bt with conv(Ai) disjoint conv(Bj). Badness is hereditary.
#include <bits/stdc++.h>
using namespace std; typedef vector<signed char> V; typedef unsigned u;
int S,T,n;
inline int id(int i,int j,int k){return k*(k-1)*(k-2)/6+j*(j-1)/2+i;} // i<j<k
struct OT{V s;};
int sg(const V&s,int a,int b,int c){int r=1; if(a>b){swap(a,b);r=-r;} if(b>c){swap(b,c);r=-r;} if(a>b){swap(a,b);r=-r;} return r*s[id(a,b,c)];}
// relabel so that p (extreme) first, others sorted ccw around p; mir: mirror image
bool extreme(const V&s,int n,int p,vector<int>&ord){ // find start q with all others left of pq
  for(int q=0;q<n;q++)if(q!=p){bool ok=true;for(int r=0;r<n&&ok;r++)if(r!=p&&r!=q&&sg(s,p,q,r)<0)ok=false;
    if(ok){ord.clear();for(int r=0;r<n;r++)if(r!=p)ord.push_back(r);sort(ord.begin(),ord.end(),[&](int a,int b){return a!=b&&sg(s,p,a,b)>0;});ord.insert(ord.begin(),p);return true;}}
  return false;}
void labelings(const V&s0,int n,vector<V>&out){ out.clear(); for(int m=0;m<2;m++){V s=s0;if(m)for(auto&x:s)x=-x; vector<int>o;
  for(int p=0;p<n;p++)if(extreme(s,n,p,o)){V r(s.size());for(int k=2;k<n;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++)r[id(i,j,k)]=sg(s,o[i],o[j],o[k]);out.push_back(r);}}}
string canon(const V&s,int n){vector<V>l;labelings(s,n,l);V b=*min_element(l.begin(),l.end());string q((b.size()+7)/8,0);for(size_t i=0;i<b.size();i++)if(b[i]>0)q[i/8]|=1<<(i%8);return q;}
V unp(const string&q,int n){V s(n*(n-1)*(n-2)/6);for(size_t i=0;i<s.size();i++)s[i]=(q[i/8]>>(i%8)&1)?1:-1;return s;}
struct Chk{ int n; vector<vector<pair<u,u>>> rad; vector<u> hot; 
 // colouring: points coloured 0..S-1 (A) or S..S+T-1 (B), forbid radon pair X|Y with X mono in A-col, Y mono in B-col
 vector<pair<u,u>> R; vector<vector<pair<u,u>>> at; // at[v]: radon pairs with max element v (X,Y)
 void build(const V&s,int n_){n=n_;at.assign(n,{});for(int l=3;l<n;l++)for(int k=2;k<l;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++){
   int a=s[id(i,j,k)],b=s[id(i,j,l)],c=s[id(i,k,l)],d=s[id(j,k,l)];u X=0,Y=0;(d>0?X:Y)|=1u<<i;(c<0?X:Y)|=1u<<j;(b>0?X:Y)|=1u<<k;(a<0?X:Y)|=1u<<l;at[l].push_back({X,Y});}}
 u cls[8];
 bool rec(int v,u A,int ua,int ub){ if(v==n)return true; bool isA=A>>v&1; int lo=isA?0:S, used=isA?ua:ub, mx=isA?S:T;
   for(int c=0;c<min(used+1,mx);c++){ cls[lo+c]|=1u<<v; bool ok=true;
     u me=cls[lo+c];
     for(auto&[X,Y]:at[v]){ u mine=(X>>v&1)?X:Y,oth=mine==X?Y:X; if((mine&~me))continue; for(int o=isA?S:0;o<(isA?S+T:S);o++)if(!(oth&~cls[o])){ok=false;break;} if(!ok)break;}
     if(ok&&rec(v+1,A,isA?max(ua,c+1):ua,isA?ub:max(ub,c+1))){return true;}
     cls[lo+c]&=~(1u<<v);}
   return false;}
 bool cov(u A){memset(cls,0,sizeof cls);return rec(0,A,0,0);}
 bool bad(){ // true if every partition coverable
   static thread_local deque<u> h; 
   for(size_t i=0;i<h.size();i++)if(!cov(h[i]&((1u<<n)-1))){u x=h[i];h.erase(h.begin()+i);h.push_front(x);return false;}
   u full=(1u<<n); u lim=S==T?full/2:full;
   for(u A=0;A<lim;A++)if(!cov(A)){h.push_front(A);if(h.size()>40)h.pop_back();return false;}
   return true;}
};

// usage: x S T n infile outfile part parts : extend bad classes on n points -> bad classes on n+1
int main(int c,char**v){S=atoi(v[1]);T=atoi(v[2]);n=atoi(v[3]);int part=atoi(v[6]),parts=atoi(v[7]);
 int len=(n*(n-1)*(n-2)/6+7)/8; ifstream f(v[4],ios::binary); string q(len,0); set<string> nx; long ext=0,bd=0,idx=0; Chk ck; auto t0=time(0);
 while(f.read(&q[0],len)){ if(idx++%parts!=part)continue; V base=unp(q,n); vector<V> L; labelings(base,n,L); sort(L.begin(),L.end());L.erase(unique(L.begin(),L.end()),L.end());
   vector<pair<int,int>> pr; for(int j=1;j<n;j++)for(int i=0;i<j;i++)pr.push_back({i,j});
   for(auto&b:L){ V s=b; s.resize((n+1)*n*(n-1)/6);
     auto go=[&](auto&&self,size_t x)->void{ if(x==pr.size()){ext++; ck.build(s,n+1); if(!ck.bad())return; bd++; nx.insert(canon(s,n+1));return;}
       auto[i,j]=pr[x]; for(int z=1;z>=-1;z-=2){ if(i==0&&z<0)break; s[id(i,j,n)]=z; bool ok=true;
         for(int h=0;h<i&&ok;h++){int a=s[id(h,i,j)],b2=s[id(h,i,n)],c2=s[id(h,j,n)],d=z;if((a!=b2)+(b2!=c2)+(c2!=d)>1)ok=false;}
         if(ok)self(self,x+1);} };
     go(go,0);}
   if(idx%2000<parts){fprintf(stderr,"%ld ext %ld bad %ld cls %zu t %ld\n",idx,ext,bd,nx.size(),(long)(time(0)-t0));}
 }
 ofstream o(v[5],ios::binary); for(auto&k:nx)o<<k; printf("part %d: in %ld ext %ld badlab %ld classes %zu time %ld\n",part,idx,ext,bd,nx.size(),(long)(time(0)-t0)); }
