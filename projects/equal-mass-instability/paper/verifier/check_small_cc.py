"""Planar Newtonian equal-mass central configurations for n=3,...,7.
Standard-library interval proof of 34 distinct unstable shapes.
Uses the published count theorem separately for exhaustiveness.
Coordinates below are Newton-refined guesses from Moczurad and
Zgliczynski, arXiv:1812.07279 Appendix A.2, rescaled to unit masses
and unit angular velocity, with first y coordinate fixed to zero.
The guesses enter as integers times 10^-13. Their accuracy is proved here.
"""
from fractions import Fraction as F
from math import isqrt
from collections import Counter

SEEDS = [
    (10772173450159, -10772173450159, 0, 0, 0),
    (8326831776556, -4163415888278, -7211247851537, -4163415888278, 7211247851537),
    (14368019919242, -4543792806857, 0, -14368019919242, 0, 4543792806857, 0),
    (9854928198380, 0, -9854928198380, -9854928198380, 0, 0, 9854928198380),
    (11804693362876, -6066946730847, -9834499596262, -6066946730847, 9834499596262, 329200098818, 0),
    (11640618280765, -5820309140382, -10081071146900, -5820309140382, 10081071146900, 0, 0),
    (17429032118739, -8221007565681, 0, 8221007565681, 0, -17429032118739, 0, 0, 0),
    (12508488700583, 0, -12508488700583, 0, 0, -12508488700583, 0, 0, 12508488700583),
    (15280752937369, -3253182936415, -11490245509062, 5216530974963, 402346169892, -13012742933040, 8010613690070, -4231358042876, 3077285649100),
    (13125352664667, -4800298049489, -12216055877735, 1688869895668, -2478221461525, -11271144217257, 3078194791702, 1257219706412, 11616082547558),
    (11123624494760, 3437389007926, -10579195560562, 3437389007926, 10579195560562, -8999201255306, 6538302430059, -8999201255306, -6538302430059),
    (20122746801018, -11361253417417, 0, 11361253417417, 0, 3699206260100, 0, -20122746801018, 0, -3699206260100, 0),
    (15863051296927, 0, -13352252972507, 5376628679198, 0, 0, 13352252972507, -15863051296927, 0, -5376628679198, 0),
    (16594518848040, -8297259424020, -14371274885982, 6600366217449, 0, -3300183108725, -5716084818591, -8297259424020, 14371274885982, -3300183108725, 5716084818591),
    (16207290707104, -10283167464030, -12527279791371, 5967521527357, -1078910978451, 2146011373756, 12580175325352, -11085330281791, 6323102764981, -2952325862397, -5297087320510),
    (12225705607185, -6112852803593, -10587771635012, 6112852803593, -10587771635012, 6112852803593, 10587771635012, -12225705607185, 0, -6112852803593, 10587771635012),
    (12671162820924, -6335581410462, -10973548898409, 5881681589083, -10187371346234, 5881681589083, 10187371346234, -11763363178166, 0, -6335581410462, 10973548898409),
    (18165801025155, -2745490178793, -12728275435604, 8824795249816, 238815675038, 247146751030, 1145788808290, -16550568817309, 7488324158920, -7941684029901, 3855346793356),
    (14181538123192, -7061790988010, -10464775628310, 5558787103982, -10358217651027, 4314210611145, 6393172232875, -11685792305874, 1278688843088, -5306952544436, 13151132203376),
    (13344595474407, 4123706784651, -12691464483258, 4123706784651, 12691464483258, 0, 0, -10796004521855, 7843756417666, -10796004521855, -7843756417666),
    (22545436016479, 6869433943209, 0, 14129172722788, 0, 0, 0, -6869433943209, 0, -22545436016479, 0, -14129172722788, 0),
    (18689703681350, 0, -14242202853166, 9128018585747, 0, 0, 14242202853166, 0, 0, -18689703681350, 0, -9128018585747, 0),
    (13209170378016, -2939316929304, -12877988898293, 8235783021707, 10327345258817, 8235783021707, -10327345258817, -2939316929304, 12877988898293, -11901051281411, 5731244234254, -11901051281411, -5731244234254),
    (14140340636651, 7070170318326, -12245894209505, 7070170318326, 12245894209505, 0, 0, -7070170318326, -12245894209505, -14140340636651, 0, -7070170318326, 12245894209505),
    (15871985026835, -2895374532933, -15605662914664, 6270110031191, 7706133829506, 6102881753020, -7339321426842, -3237281110861, 14220858745413, -13391695260188, 5777136877900, -8720625907065, -4759145111313),
    (15625391865073, -7810653345647, -13533165381803, 6625062317783, -11472944844980, 4874287613681, 4376085039516, 232417264458, 15244979387185, -13319868056454, 7419200041726, -6226637658894, -2034154241644),
    (16022628497825, -2018981214717, -15440160179402, 5369676221378, -6586716548579, 5369676221378, 6586716548579, -2018981214717, 15440160179402, -11362009255573, 6032450852923, -11362009255573, -6032450852923),
    (16511912582602, 5284733198543, -12809317211608, 5694600441682, 1318550638946, 2125752048570, 14752629338569, -5090679519137, 2872635029256, -15840191647428, 4661714889205, -8686127104832, -10796212684367),
    (17108998807075, -8923057682865, -14597838256700, 6895161517789, -2440245369237, 6401628747241, 11956992068859, -1514034634125, -7155819236478, -13540730316608, 774036462429, -6427966438508, 11462874331127),
    (17844285000049, -4897183535493, -16336402257442, 7870959249376, 0, -934205288609, -6710366527401, -934205288609, 6710366527401, -14052466601220, 0, -4897183535493, 16336402257442),
    (18773889732954, -9386944866477, -16258665436586, 9334668172362, 0, 0, 0, -4667334086181, -8084059773163, -9386944866477, 16258665436586, -4667334086181, 8084059773163),
    (19069956289247, -9940527079484, -15744399537969, 9734854117245, 0, 701178520508, 0, -4812467384016, -7749667439538, -9940527079484, 15744399537969, -4812467384016, 7749667439538),
    (18957553187106, 2890366670925, -13367201047007, 9495821821168, 600950256329, 950307731959, 2641939735969, -6937303356428, 6511957878461, -14613920278159, 12075684533209, -10742825776572, -8463331356961),
    (20756553714703, -2337823969768, -13655328931532, 11911601269759, 158015851035, 4036354629999, 585871919567, -3611586427982, 1895217158658, -19574442778904, 6904760097698, -11180656437807, 4111463904574),
]
S=10**26
R=S//10**10

def require(test, message):
    if not test:
        raise ArithmeticError(message)

class I:
    """Integer endpoints in units of 1/S."""
    def __init__(self, lo, hi=None):
        self.lo=lo
        self.hi=lo if hi is None else hi
    def __add__(self,b):
        return I(self.lo+b.lo,self.hi+b.hi)
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self,b):
        return self+(-b)
    def __mul__(self,b):
        p=(self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi)
        return I(min(p)//S,-((-max(p))//S))
    def reciprocal(self):
        require(self.lo>0,'reciprocal argument')
        return I(S*S//self.hi,-((-S*S)//self.lo))
    def sqrt(self):
        require(self.lo>0,'square root argument')
        return I(isqrt(S*self.lo),isqrt(S*self.hi)+1)
    def bound(self):
        return max(abs(self.lo),abs(self.hi))

ZERO=I(0)
ONE=I(S)

def array(n):
    return [[ZERO for _ in range(n)] for _ in range(n)]

def eye(n):
    return [[ONE if i==j else ZERO for j in range(n)] for i in range(n)]

def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),ZERO)

def matmul(A,B):
    columns=list(zip(*B))
    return [[dot(row,col) for col in columns] for row in A]

def inverse_mid(A):
    """Gauss-Jordan over Q, then enclose the resulting entries."""
    n=len(A)
    M=[[F(x.lo+x.hi,2*S) for x in row]+[F(i==j) for j in range(n)]
       for i,row in enumerate(A)]
    for i in range(n):
        k=next(k for k in range(i,n) if M[k][i])
        M[k],M[i]=M[i],M[k]
        M[i]=[x/M[i][i] for x in M[i]]
        for k in range(n):
            if k!=i:
                M[k]=[x-M[k][i]*y for x,y in zip(M[k],M[i])]
    return [[I(x*S//1,-((-x*S)//1)) for x in row[n:]] for row in M]

def evaluate(seed, radius):
    """Gradient and Jacobian of |x|^2/2+U, plus inertia."""
    x=[I(z*(S//10**13)-radius,z*(S//10**13)+radius) for z in seed]
    x.insert(1,ZERO)
    require(x[0].lo>0,'rotation gauge')
    f=x.copy()
    m=len(x)
    J=eye(m)
    for i in range(0,m,2):
        for j in range(0,i,2):
            a=[x[i+u]-x[j+u] for u in range(2)]
            r2=dot(a,a)
            ir2=r2.reciprocal()
            ir3=ir2*r2.sqrt().reciprocal()
            for u in range(2):
                f[i+u]=f[i+u]-a[u]*ir3
                f[j+u]=f[j+u]+a[u]*ir3
                for v in range(2):
                    h=(I(3*S)*a[u]*a[v]*ir2-(ONE if u==v else ZERO))*ir3
                    for k,l in ((i,j),(j,i)):
                        J[k+u][k+v]=J[k+u][k+v]+h
                        J[k+u][l+v]=J[k+u][l+v]-h
    return f,J,dot(x,x)

def reduced(A):
    return [row[:1]+row[2:] for row in A[:1]+A[2:]]

def certify(seed):
    f0,A0,_=evaluate(seed,0)
    _,A,inertia=evaluate(seed,R)
    C=inverse_mid(reduced(A0))
    Q=matmul(C,reduced(A))
    for c,row,e in zip(C,Q,eye(len(C))):
        rho=sum((x-y).bound() for x,y in zip(row,e))
        err=dot(c,f0[:1]+f0[2:]).bound()
        require(err*S+rho*R<R*S,'contraction')
    m=len(A)
    V=array(m)
    for j in range(0,m,2):
        V[j][j+1]=I(2*S)
        V[j+1][j]=I(-2*S)
    B=[z+e for z,e in zip(array(m),eye(m))]+[h+v for h,v in zip(A,V)]
    B2=matmul(B,B)
    P=B2
    for k in (1,2):
        signed=sum((row[i] for i,row in enumerate(P)),ZERO)
        if k%2:
            signed=-signed
        if signed.hi<6*S:
            return inertia,k,signed.hi-6*S
        if k==1:
            T=signed-I(6*S)
            P=matmul(P,B2)
        else:
            gap=T*T-(signed-I(6*S))
            if gap.hi<0:
                return inertia,3,gap.hi
    raise ArithmeticError(('trace test unresolved',m//2,seed))

def main():
    required={3:2,4:4,5:5,6:9,7:14}
    seen={n:[] for n in required}
    stats=Counter()
    max_upper=None
    for seed in SEEDS:
        n=(1+len(seed))//2
        require(len(seed)==2*n-1,'seed length')
        v,k,u=certify(seed)
        for w in seen[n]:
            require(v.hi<w.lo or w.hi<v.lo,'overlapping inertia')
        seen[n].append(v)
        stats[n,k]+=1
        print('n, shape, test number, residual upper rounded up to 0.001:',
              n,len(seen[n]),k,F(-((-u*1000)//S),1000))
        max_upper=u if max_upper is None else max(u,max_upper)
    require({n:len(a) for n,a in seen.items()}==required,'counts')
    print('Certified counts by (n,k):',dict(stats))
    print('Largest residual upper bound rounded upwards to 0.001:',
          F(-((-max_upper*1000)//S),1000))
if __name__=='__main__':
    main()
