#include <bits/stdc++.h>
using namespace std;using ull=unsigned long long; int n,k,m; ull fullmask; uint64_t nodes=0; vector<int> path,sol; unordered_set<ull> tested; mt19937 g(111);
int fold(int x){x%=n;if(x<0)x+=n;return min(x,n-x);}
// Exact DFS: fixing 0 then +least S distance is WLOG by even cycle rotation,
// translation, and reflection. Choices are both signs and every unused distance of required side.
bool dfs(int cur,ull vis,unsigned S,unsigned T,int level){
 ++nodes;unsigned U=level%2?T:S;
 if(level==m-1){if(!U|| (U&(U-1)))abort();int d=__builtin_ctz(U)+1; if(fold(cur)==d){sol=path;return true;}return false;}
 while(U){int i=__builtin_ctz(U),d=i+1;unsigned b=1u<<i;U^=b;
  for(int sg:{1,-1}){int nxt=(cur+n+sg*d)%n;if(vis>>nxt&1)continue;path.push_back(nxt);if(dfs(nxt,vis|(1ull<<nxt),S^(level%2?0:b),T^(level%2?b:0),level+1))return true;path.pop_back();}
 }
 return false;
}
bool solve(unsigned S){unsigned T=((1u<<m)-1)^S;int f=__builtin_ctz(S);path={0,f+1};nodes=0;sol.clear();return dfs(f+1,(1ull<<0)|(1ull<<(f+1)),S^(1u<<f),T,1);}
unsigned mult(unsigned S,int u){unsigned R=0;while(S){int i=__builtin_ctz(S);S^=1u<<i;R|=1u<<(fold(u*(i+1))-1);}return R;}
void verify(unsigned S){if((int)sol.size()!=m)abort();ull v=0;unsigned A=0,B=0;for(auto x:sol){if(v>>x&1)abort();v|=1ull<<x;}for(int j=0;j<m;j++){int d=fold(sol[(j+1)%m]-sol[j]);if(!d)abort();unsigned b=1u<<(d-1);auto &t=j%2?B:A;if(t&b)abort();t|=b;}if(A!=S||B!=(((1u<<m)-1)^S))abort();}
int main(int argc,char**argv){n=atoi(argv[1]);k=(n-1)/4;m=2*k;fullmask=(1ull<<m)-1;ull total=0,reps=0,found=0,abs=0,maxnodes=0;unsigned hard=0;for(unsigned S=0;S<(1u<<m);S++){if(__builtin_popcount(S)!=k)continue;total++;if(tested.count(S))continue;reps++;for(int u=1;u<n;u++)if(gcd(u,n)==1){unsigned R=mult(S,u);tested.insert(R);tested.insert(fullmask^R);}bool ok=solve(S);if(ok){verify(S);found++;}else abs++;if(nodes>maxnodes){maxnodes=nodes;hard=S;}cout<<n<<" "<<S<<" "<<ok<<" "<<nodes<<" ";for(int x:sol)cout<<x<<",";cout<<"\n";if(reps%100==0)cerr<<"progress n="<<n<<" reps="<<reps<<" maxnodes="<<maxnodes<<"\n";}
 cerr<<"TOTAL n="<<n<<" partitions="<<total<<" orbit reps="<<reps<<" found="<<found<<" absent="<<abs<<" covered="<<tested.size()<<" hardest="<<hard<<" maxnodes="<<maxnodes<<"\n";}
