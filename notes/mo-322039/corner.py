"""Compute numerical slice volumes for the four-site square assignment."""
from itertools import permutations
import numpy as np
from scipy.optimize import linprog
from scipy.spatial import HalfspaceIntersection, ConvexHull

G = np.array([(0,0),(0,1),(1,0),(1,1)], dtype=int)


def inequalities(x,y):
    constraints = []
    for p in permutations(range(4)):
        diff=(G[list(p)]-G)
        a=diff[:3].reshape(6)
        b=x*diff[3,0]+y*diff[3,1]
        if np.any(a):
            constraints.append((*a,b))
    for i in range(6):
        e=np.zeros(6)
        e[i]=1
        constraints.append((*e,-1))
        constraints.append((*(-e),0))
    return np.array(constraints)


def density(x,y):
    half = inequalities(x,y)
    a,b=half[:,:6], half[:,6]
    c=np.array([0,0,0,0,0,0,-1])
    lp=linprog(c,A_ub=np.column_stack((a,np.linalg.norm(a,axis=1))),b_ub=-b,bounds=(None,None))
    assert lp.success and lp.x[-1] > 0
    vertices=HalfspaceIntersection(half,lp.x[:6]).intersections
    hull=ConvexHull(vertices)
    return 24*hull.volume


def proposed(x,y):
    return -4*x**3*y+6*x**2*y-4*x*y**3+6*x*y**2


if __name__ == "__main__":
    for x,y in [(0.25,0.25),(.25,.5),(.25,.75),(.2,.7),(.5,.5),(.75,.75),(.8,.9)]:
        exact_form=proposed(x,y)
        val=density(x,y)
        print(x,y,round(val,9),round(exact_form,9),round(val-exact_form,9))

