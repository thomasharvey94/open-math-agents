"""Plot the two checked planning layouts in local kilometres."""
import json
from pathlib import Path
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
import numpy as np

from check import certify
from existing_sites import best_existing


def main():
    here=Path(__file__).resolve().parent
    data=json.loads((here/"oregon-certificate.json").read_text())
    bounds=certify(data)
    winner=min(range(len(bounds)),key=lambda i:bounds[i][1])
    candidate=data["candidates"][winner]
    sites=data["terminals"]
    xy=np.array([t["location"] for t in sites])/1000
    weights=np.array([t["population"] for t in sites])
    extra=np.array(candidate["internal_micrometres"])/10**9
    _,existing_cost,existing=best_existing(sites)
    fig,axes=plt.subplots(1,2,figsize=(8.6,7.0),sharex=True,sharey=True,layout="constrained")
    for ax,edges,points,title,cost in zip(
        axes,(existing,candidate["tree"]),(xy,np.vstack((xy,extra))),
        ("Junctions at existing sites","Additional junctions allowed"),
        (float(existing_cost)/1000,float(bounds[winner][1])/1000)):
        n=len(points)
        adj=[[] for _ in range(n)]
        for i,j in edges:
            adj[i].append(j)
            adj[j].append(i)
        def population(node,parent):
            return (weights[node] if node<len(sites) else 0)+sum(population(j,node) for j in adj[node] if j!=parent)
        for i,j in edges:
            fraction=population(j,i)/weights.sum()
            flow=np.sqrt(fraction*(1-fraction))
            ax.plot(points[[i,j],0],points[[i,j],1],color="#17656b",lw=7*flow,solid_capstyle="round")
        ax.scatter(xy[:,0],xy[:,1],s=28+weights/4500,color="#183452",edgecolor="white",linewidth=.8,zorder=3)
        if len(points)>len(sites):
            new=[p for p in extra if np.min(np.linalg.norm(xy-p,axis=1))>0.02]
            if new:
                arr=np.array(new)
                ax.scatter(arr[:,0],arr[:,1],s=36,marker="D",c="#ca6638",edgecolors="white",linewidth=.6,zorder=4)
        for t,p in zip(sites,xy):
            dx,dy={"Benton":(-5,6),"Linn":(4,-8),"Marion":(5,1),"Polk":(-4,4),
                   "Lane":(5,1),"Yamhill":(5,1)}[t["name"]]
            ax.annotate(t["name"],p,xytext=(dx,dy),textcoords="offset points",
                        ha="right" if dx<0 else "left",fontsize=9)
        ax.set(title=f"{title}\n{cost:.3f} normalized km",xlabel="Local easting (km)",ylim=(-62,92),xlim=(-39,23),aspect="equal")
        ax.grid(alpha=.16)
        for spine in ax.spines.values(): spine.set_color("#b6c1c5")
    axes[0].set_ylabel("Local northing (km)")
    fig.suptitle("Population-weighted connections for six Oregon counties",fontsize=15)
    fig.legend(handles=[Line2D([],[],marker="o",color="none",markerfacecolor="#183452",
                                  markeredgecolor="none",label="Population center"),
                           Line2D([],[],marker="D",color="none",markerfacecolor="#ca6638",
                                  markeredgecolor="none",label="Additional junction")],
                   loc="outside lower center",ncols=2,frameon=False,fontsize=9)
    plt.rcParams["svg.hashsalt"]="oregon-weighted-2026"
    fig.savefig(here/"oregon-layout.svg",metadata={"Date":None})
    plt.close(fig)


if __name__=="__main__":
    main()
