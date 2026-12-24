/* Exact integer grid in units u^3, followed by binary64 inputs. */
#include <stdint.h>
#include <stdio.h>
#include <math.h>
#include <assert.h>
#include <float.h>
#include <stdlib.h>
#include <fenv.h>
typedef int64_t I;

static I round_int(I a, I N) {
    if (a<0) return -round_int(-a,N);
    I g=1;
    while (a>=N*g) g*=2;
    I n=a/g,r=a%g;
    return (n+(2*r>g || (2*r==g && (n&1))))*g;
}
static I gap(I a, I N) {
    I g=1;
    while (a>=N*g) g*=2;
    return g;
}

static void test_region(int p) {
    I N=1LL<<p,U=N*N,L=N*U,checked=0,hits=0;
    for (I x=L; x<L+10*U; x+=2*U)
    for (I y0=2*U; y0<10*U; y0+=gap(y0,N))
    for (int j=-1; j<=1; j+=2) {
        I y=j*y0,s=round_int(x+y,N),r=x+y-s;
        for (I t=N; t<=8*N; t+=gap(t,N))
        for (int h=-1; h<=1; h+=2) {
            I b=h*t;
            if (round_int(y+b,N)!=y) continue;
            for (int k=0; k<=8; k++) {
                I a=h*(U-k*N);
                if (round_int(x+a,N)!=x) continue;
                checked++;
                I v=round_int(a+b,N),w=round_int(r+v,N);
                I z=round_int(s+w,N),f=round_int(w-round_int(z-s,N),N);
                assert(z+f==s+w);
                I err=llabs(z+f-x-y-a-b),mass=x+a+llabs(y+b);
                I lhs=err*(L+6*U-3*N+4),rhs=(3*N-4)*mass;
                assert(lhs<=rhs);
                if (lhs==rhs) {
                    assert(x==L+2*U && a==-U+N && y==5*U && b==-4*N+4);
                    hits++;
                }
            }
        }
    }
    assert(hits==1);
    printf("grid %d %lld %lld\n",p,(long long)checked,(long long)hits);
}

int main(void) {
    _Static_assert(DBL_MANT_DIG==53 && FLT_RADIX==2, "need binary64");
    assert(fegetround()==FE_TONEAREST);
    for (int p=4;p<=8;p++) test_region(p);
    double x,a,y,b;
    while (scanf("%la,%la,%la,%la",&x,&a,&y,&b)==4) {
        assert(fabs(x)>=fabs(y));
        double s=x+y,r=y-(s-x),v=a+b,w=r+v;
        double z=s+w,f=w-(z-s);
        printf("pair %a %a %a %a %a %a\n",x,a,y,b,z,f);
    }
}
