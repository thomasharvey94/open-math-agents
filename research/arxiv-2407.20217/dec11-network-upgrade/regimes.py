"""Exact witnesses showing each of the eight profiles can be strictly necessary."""
from fractions import Fraction as F
from design import compare


def mixture(rows):
    return [(F(w,1000),F(p,20),F(q,20)) for w,p,q in rows]


def verify():
    laws=[
        [(1,F(1,2),F(9,20))],
        mixture([(531,7,19),(469,15,1)]),
        mixture([(409,8,1),(591,14,19)]),
        [(1,F(1,2),F(51,100))],
        [(1,F(1,2),F(1,20))],
        mixture([(594,4,19),(406,7,1)]),
        mixture([(749,5,1),(120,6,19),(27,7,19),(104,19,1)]),
        [(1,F(9,20),F(19,20))],
    ]
    for i,law in enumerate(laws,1):
        best,winners,rates=compare(law)
        assert [j for j,_ in winners]==[i]
        margin=best-max(v for j,v in enumerate(rates,1) if j!=i)
        print("profile",i,"strict advantage over other seven:",float(margin))
    operating=[(F(3,4),F(99,100),F(17,20)),(F(1,4),F(1,2),F(4,5))]
    best,winners,rates=compare(operating)
    mean_p=sum(w*p for w,p,q in operating)
    mean_q=sum(w*q for w,p,q in operating)
    _,naive,_=compare([(1,mean_p,mean_q)])
    assert winners[0][0]==8 and naive[0][0]==1
    assert best-rates[0]>F(1,100)
    print("regime-aware/plug-in design true connectivity",float(best),float(rates[0]))


if __name__=="__main__":
    verify()
