// Exact odd squarefree and signed prefix counts for Sage's window seeds.
#include <algorithm>
#include <cmath>
#include <iostream>
#include <unordered_map>
#include <vector>
using i64 = long long;
constexpr int limit = 4000000;
std::vector<int> mu(limit+1,1), mertens(limit+1), odd_sf(limit+1);
std::unordered_map<i64,i64> mertens_cache, squarefree_cache;

i64 M(i64 n) {
    if (n <= limit) return mertens[n];
    auto it = mertens_cache.find(n);
    if (it != mertens_cache.end()) return it->second;
    i64 result = 1;
    for (i64 l=2,r; l<=n; l=r+1) {
        i64 q=n/l;
        r=n/q;
        result -= (r-l+1)*M(q);
    }
    return mertens_cache[n]=result;
}

i64 odd_count(i64 n) {
    if (n<=limit) return odd_sf[n];
    auto it=squarefree_cache.find(n);
    if (it!=squarefree_cache.end()) return it->second;
    i64 result=0;
    for (i64 d=1; d*d<=n; d+=2)
        if (mu[d]) result += mu[d]*((n/(d*d)+1)/2);
    return squarefree_cache[n]=result;
}

i64 odd_signed(i64 n) {
    i64 result=0;
    for (; n; n/=2) result+=M(n);
    return result;
}

int main() {
    std::vector<bool> composite(limit+1);
    for (int p=2;p<=limit;p++) {
        if (composite[p]) continue;
        for (int j=p;j<=limit;j+=p) {
            if (j!=p) composite[j]=true;
            mu[j]=-mu[j];
        }
        for (i64 j=i64(p)*p;j<=limit;j+=i64(p)*p) mu[j]=0;
    }
    for (int n=1;n<=limit;n++) {
        mertens[n]=mertens[n-1]+mu[n];
        odd_sf[n]=odd_sf[n-1]+((n%2) && mu[n]);
    }
    i64 n;
    while (std::cin>>n) {
        if (n<0 || n>i64(limit)*limit) return 1;
        i64 q6=0,m6=0,sign=1;
        for (i64 x=n;x;x/=3) {
            q6+=sign*odd_count(x);
            m6+=odd_signed(x);
            sign=-sign;
        }
        std::cout<<odd_count(n)<<' '<<odd_signed(n)<<' '<<(q6-m6)/2<<'\n';
    }
}
