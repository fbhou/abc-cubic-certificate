// Regression test of the unmodified geometric routines against direct enumeration.
#define ABC_GEOMETRY_TEST
#define main sieve_main
#include "sieve.cpp"
#undef main

// Compiled in the same translation unit as the production CF/lattice routines.
#include <map>
#include <set>
#include <tuple>
constexpr int TESTLIMIT=256;

static vector<pair<int,int>> recovered;
void capture_point(const Z &a,const Z &c) {
    if(a>0 && c>0 && c<TESTLIMIT && a*2<=c && gcd(a,c)==1)
        recovered.emplace_back(int(a.get_si()),int(c.get_si()));
}


int main(){
    minbits=1;maxbits=8;phase=3;
    const int roots[]={1,2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,32,37,41,49,64,81};
    B all=0, viaCF=0, viaBox=0, factor2=0;
    for (int A:roots)for(int B0:roots)for(int C:roots){
        if(gcd(A,B0)>1||gcd(A*B0,C)>1)continue;
        nf=0;
        for(int i=0;i<3;i++){
            int m=(i==0?A:i==1?B0:C);
            if(m>1)fs[nf++]={m,i,0,1,1,0};
        }
        int D=A*B0*C;
        map<pair<int,int>,set<pair<int,int>>> requested;
        for(int c=C;c<TESTLIMIT;c+=C)for(int a=A;a*2<=c;a+=A){
            if((c-a)%B0||gcd(a,c)>1)continue;
            ++all;
            int gap=0;
            B product=D;
            while(product<4*a*(c-a)){++gap;product*=2;}
            if(4*a*(c-a)<D) {
                requested[{-1,0}].insert({a,c});
                ++viaCF;
            }
            else{
                int bit=31-__builtin_clz(unsigned(c));
                requested[{bit,gap}].insert({a,c});
                ++viaBox;
                if(B(a)*(B(1)<<(bit+2))>product)++factor2;
            }
        }
        for(auto &it:requested){
            recovered.clear();
            auto [bit,gap]=it.first;
            if(bit<0)cf(6,0,8*scale);
            else {setup(6,0,8*scale);enumerate_box(bit,gap);}
            for(auto &item:recovered)it.second.erase(item);
            if(!it.second.empty()){
                cerr<<"Missed "<<A<<" "<<B0<<" "<<C<<" "<<bit<<" "<<gap<<endl;
                return 1;
            }
        }
    }
    cout<<"Checked "<<all<<" primitive-sum/divisor choices; CF "<<viaCF
        <<", lattice "<<viaBox<<", requiring enlarged rectangle "<<factor2<<". Zero misses."<<endl;
    return (viaCF>0 && viaBox>0 && factor2>0)?0:2;
}

