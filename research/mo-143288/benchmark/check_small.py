"""Independent dense checks of the graph energies, elimination and sharp factor."""
import numpy as np
from scipy.linalg import eigh
from scipy.sparse import csr_matrix
from lift import prepare


def check(S,B,shift):
    mass=S.sum(axis=0)
    r=B@mass
    D=np.diag(S@r)
    W=S*r
    G=mass[:,None]*B*mass
    L=D-S@B@S.T
    Q=np.diag(2*mass*r)-G
    P=D-W@np.linalg.solve(Q,W.T)
    I=np.eye(len(D))
    sp=eigh(L+shift*I,P+shift*I,eigvals_only=True)
    if not (sp[0]>1-1e-10 and sp[-1]<3+1e-10):
        raise ValueError("spectral equivalence failed")
    sys=prepare(csr_matrix(S),csr_matrix(B),shift/np.median(D.diagonal()))
    v=np.linspace(.1,1.1,len(D))
    np.testing.assert_allclose(sys.L@v,L@v,atol=1e-10)
    np.testing.assert_allclose(sys.lift_inverse@v,np.linalg.solve(P+shift*I,v),rtol=2e-10)
    means=S.T@v/mass
    energy=np.sum(W*(v[:,None]-means)**2)+.5*np.sum(G*(means[:,None]-means)**2)
    np.testing.assert_allclose(energy,v@L@v,atol=1e-10)
    return sp


if __name__=="__main__":
    rng=np.random.default_rng(143288)
    for _ in range(24):
        S=rng.uniform(.1,1,(9,6))
        B=rng.uniform(.01,1,(6,6))
        B+=B.T.copy()
        check(S,B,.25)
        np.testing.assert_allclose(check(S,np.diag(B.diagonal()),.25),1,atol=1e-10)
    spec=check(np.eye(2),np.array([[0.,1.],[1.,0.]]),1e-5)
    np.testing.assert_allclose(spec[-1],(2+1e-5)/(2/3+1e-5))
    print("24 symmetric nonnegative affinities, 24 exact diagonal-feature cases,",
          "bipartite near-attainment",spec[-1])
