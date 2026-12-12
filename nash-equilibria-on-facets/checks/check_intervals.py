"""Exact rational endpoint checks for the six-facet construction."""
from fractions import Fraction as Q
from itertools import combinations

P, C, V = Q(1,20), Q(3,5), Q(19,20)
lo, hi = Q(-1,10), Q(11,10)
def M(u,v):
    return (u-Q(1,3))*(v-Q(7,12))

def G(j,u,v):
    return v-Q(1,4)-u/2-j*M(u,v)/100-Q(j*j,100000)

def N(x,t):
    return (x+1)*t-2*x+Q(2,9)

def D(x,t,y):
    return (y-V)*N(x,t)

def F(i,x,t,y):
    a = (252*x+126)*t-379*x+58
    b = (6426-5355*x)*t+1910*x-3192
    return (1-y)*a+y*b+i*D(x,t,y)

def n(x):
    return (2*x-Q(2,9))/(x+1)

def U(x):
    return 125*(x-Q(2,5))*(x-Q(3,5))

def W(x):
    return -8800*(x-Q(7,10))*(x-Q(3,4))

def signs(values):
    return ''.join('+' if z>0 else '-' if z<0 else '0' for z in values)

def left():
    for u in map(Q,(0,1)):
        for j in (1,2,3):
            assert signs(G(j,u,v) for v in (0,1))=='-+'
            assert (G(j,u,Q(1,3))>0)==(u==0)
    beta, a = Q(11,67), Q(1,3)
    assert signs(G(j,beta,a) for j in (1,2,3))=='++-'
    for j,k in combinations((1,2,3),2):
        def height(u):
            return Q(1,4)+u/2-Q(j*k,100000)
        def polynomial(u):
            return M(u,height(u))+Q(j+k,1000)
        assert signs(polynomial(Q(t)) for t in ('1/3','1/2','2/3'))=='+-+'
        for i in (1,2,3):
            for u in map(Q,(0,1,2)):
                assert G(i,u,height(u))+i*polynomial(u)/100 == -Q((i-j)*(i-k),100000)
    print("Left block: 10 pairs, 13 simple roots.")

def brackets():
    count = 0
    def check(point, endpoints, rows=(0,1), negative=False):
        nonlocal count
        for l,r,test in endpoints:
            l,r=Q(l),Q(r)
            assert l<r
            for i in rows:
                assert signs([F(i,*point(l)),F(i,*point(r))])==test, (i,l,r,test)
                count+=1
            if negative:
                assert all(D(*point(w))<=0 for w in (l,r))
    a=('0','.03','+-')
    b=('2/3','.70','-+')
    c=('.85','.90','+-')
    d=('.69','.70','-+')
    e=('.75','.76','+-')
    check(lambda z:(P,P,z),[a],negative=True)
    check(lambda z:(z,z,C),[b,c],negative=True)
    check(lambda z:(z,z,z),[a,b,c],negative=True)
    check(lambda z:(P,z,z),[a,('.45','.51','-+')],negative=True)
    check(lambda z:(z,C,C),[('.50','.52','+-')],negative=True)
    assert all(F(i,z,z,z)!=0 for z in (P,C) for i in (0,1))
    for x in map(Q,(-2,0,1,2)):
        assert (x+1)*F(0,x,n(x),0)==U(x)
        assert (x+1)*F(0,x,n(x),1)==W(x)
        assert N(x,x)==(x-Q(1,3))*(x-Q(2,3))
    for x in (lo,hi,P,Q(1,3),Q(2,3)):
        assert 0<U(x)/(U(x)-W(x))<Q(1,10)
    assert n(lo)<0 and Q(9,10)<n(hi)<V
    assert n(Q(1,9))==0 and n(Q('.76'))<V
    check(lambda z:(z,z,V),[b,c],(0,))
    check(lambda z:(P,z,V),[('.49','.52','-+')],(0,))
    check(lambda z:(z,V,V),[('.90','.94','+-')],(0,))
    check(lambda z:(z,n(z),C),[d,e],(0,))
    check(lambda z:(z,n(z),n(z)),[('1/9','.12','+-'),d,e],(0,))
    for y in (0,1):
        check(lambda z:(P,z,y),[[('-.30','-.26','-+'),('.49','.52','-+')][y]])
        check(lambda z:(z,y,y),[[('.15','.16','+-'),('.93','.95','+-')][y]])
    for x,interval in ((lo,('.40','.60','-+')),(hi,('1.5','2.1','-+'))):
        check(lambda z:(x,z,V),[interval],(0,))
        check(lambda z:(x,z,C),[interval])
        check(lambda z:(x,x,z),[('0','.20','+-')])
    assert count==45
    print("Right block:", count, "univariate brackets with strict endpoint signs.")
    print("Interior:", 3*4*2+6*3+2, "  Six facets:", 6*9)
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    left()
    brackets()
