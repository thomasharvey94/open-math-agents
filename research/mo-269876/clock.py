"""An exact clock/reading distinction for an example with 20% stationary outage."""
from fractions import Fraction as F

def transition(t):
    outage = F(1,5)
    stationary = (1-outage,outage)
    return tuple(tuple(stationary[j] + F(1,2)**t*(int(i==j)-stationary[j])
                       for j in range(2)) for i in range(2))

def mul(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))

def main():
    fixed = transition(2)
    short,long = transition(1),transition(3)
    pooled = tuple(tuple((short[i][j]+long[i][j])/2 for j in range(2)) for i in range(2))
    assert mul(short,short)==fixed and mul(short,fixed)==long
    assert (F(1)+F(3))/2==2
    threshold=F(23,40)
    assert fixed[1][0]==F(3,5) and pooled[1][0]==F(11,20)
    assert pooled[1][0]<threshold<fixed[1][0]
    assert all(sum(row)==1 for P in (pooled,fixed) for row in P)
    print("Recovery at deadline 2:",fixed[1][0],"vs at next reading:",pooled[1][0])
    print("The two probabilities lie on different sides of the illustrative 23/40 threshold.")

if __name__=="__main__":
    main()
