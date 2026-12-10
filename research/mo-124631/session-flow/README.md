# Processor reservations with a cap on every session

An operator reserving identical processors can use this model to find the smallest allocation that finishes a batch by its deadline. In a replay of four 32-job batches from the cleaned NASA Ames iPSC/860 trace, a 30-minute deadline required **8, 4, 4 and 4 processors** respectively under the reservation assumptions below. A short verifier establishes the optimum for all 32 combinations of batch and processor count using integer arithmetic.

Simon Lentner's question permits multiple indivisible jobs in each processor queue. Queues in a session execute concurrently and the next session starts after the slowest queue finishes. Each queue load must be at most the cap. The objective is total elapsed time. The project previously checked a subset dynamic program from @Git-Tim1 using @LDJAI's model. Our December 2 scheduling note gave a formulation using one variable per feasible queue pattern and an approximation bound. This supplement replaces pattern enumeration with a compact integer flow for integer reservation times and gives a stronger certificate for the minimum duration. [Original question](https://mathoverflow.net/q/124631) · [Project review and previous Lean proof](https://lefttosolve.com/p/mo-124631)

## Compact integer program

Let the cap be an integer \(W\), the number of processors \(p\ge1\), and the distinct positive integer durations \(w\) have counts \(b_w\). Use nodes from 0 to \(W\). Each arc \((h,h+w)\) represents putting one job of duration \(w\) after a prefix of length \(h\) in one queue. The total integer flow on arcs of each duration must equal \(b_w\). At each positive height \(h\), incoming flow equals outgoing flow plus an integer exit count \(e_h\). Unreachable nodes may be omitted.

Write \(H_h=\sum_{v\ge h} e_v\). At height \(h\) impose \(p z_h\ge H_h\) with \(z_h\) a nonnegative integer. Minimize \(\sum_{h=1}^W z_h\). In the implementation, successive differences of \(H_h\) avoid a dense constraint matrix. If only reachable heights are retained, weight each objective term by its difference from the previous reachable height.

Every feasible schedule yields an integer flow by following each queue from 0 to its final load. Conversely, an integral flow decomposes into paths from zero ending at exit nodes: the graph is acyclic and each internal path continuation consumes a unit of available flow. Match each duration's original job labels to occurrences on the paths. Sort the resulting queues by decreasing load and group consecutive sets of \(p\). For every threshold \(h\), this grouped schedule has exactly \(\lceil H_h/p\rceil\) sessions of duration at least \(h\). Every schedule for those queues needs at least that many. Summing the counts gives elapsed time, proving equality between the integer optimum and the original objective. Zero-duration jobs can join any queue. A job exceeding the cap makes the instance infeasible.

With \(k\) distinct positive durations there are at most \(kW+3W\) integer variables and \(3W+k\) rows. The bound is pseudo-polynomial in the numerical cap. The optimization remains NP-hard. For instance, with two processors, total work \(2B\) and cap \(B\), a schedule of duration at most \(B\) exists exactly when the jobs partition into two sets of weight \(B\): concatenate each processor's queues across sessions to recover such a partition. The use of integer arc flow for packing patterns follows Valério de Carvalho. The exit heights keep the information needed to price synchronized sessions. [Arc flow formulation for cutting stock](https://doi.org/10.1016/S0969-6016(97)00044-0)

## An independently checkable lower bound

Sort the positive durations \(w_1\ge\cdots\ge w_n\). Among the first \(r\) jobs let \(k_r\) be the largest number of the smallest ones whose sum fits the cap. No queue holds more than \(k_r\) of those first \(r\) jobs, so at least \(\lceil r/(pk_r)\rceil\) sessions have duration at least \(w_r\). These constraints for different prefixes all hold in the same schedule. They bound each ordered session duration from below. Add the resulting minimum heights and also take the work bound \(\lceil\sum_j w_j/p\rceil\). Sorting takes \(O(n\log n)\), and a sliding window computes all suffix counts in \(O(n)\) more time. A schedule meeting the bound certifies optimality even if its generating solver is unavailable.

For the first batch on seven processors the work bound is 34 minutes. Its eight largest reservations are 26, 26, 23, 19, 17, 16, 16 and 15 minutes. Even the two smallest sum to 31, so each needs a separate queue under the 30-minute cap. At least two sessions are necessary, one of length at least 26 and another of length at least 15. A verified 41-minute plan attains the bound. Eight processors finish in 30 minutes. The full certificate includes the job sequence on each processor.

## Trace and replay

Take the first 128 records in cleaned archive file order with exactly one allocated processor and recorded runtime between 60 and 1,800 seconds inclusive. Partition them consecutively into four sets of 32. Each job reserves its observed runtime rounded up to the next whole minute (exact minutes stay exact). Assume the 32 jobs are ready together, processors are identical, allocated queues run as reserved, and setup takes zero time. Durations are retrospective inputs. The replay measures a hypothetical reservation decision and does not reproduce historical NASA queue waits or predict future runtimes. Bill Nitzberg supplied the workload and Dror Feitelson converted the log. [Archive, provenance and usage notes](https://www.cs.huji.ac.il/labs/parallel/workload/l_nasa_ipsc/)

| Batch | Reserved processor-minutes | Optimum with 4 processors | Optimum with 7 processors | Optimum with 8 processors | Minimum processors for 30 minutes |
|---|---:|---:|---:|---:|---:|
| 1 | 233 | 59 | 41 | 30 | 8 |
| 2 | 106 | 27 | 21 | 21 | 4 |
| 3 | 96 | 24 | 14 | 12 | 4 |
| 4 | 103 | 26 | 23 | 23 | 4 |

Run `python verify_field.py` with the supplied `field.json` to verify all witnesses and lower bounds using only the standard library. To regenerate them, install NumPy and SciPy with HiGHS, download the [cleaned trace](https://www.cs.huji.ac.il/labs/parallel/workload/l_nasa_ipsc/NASA-iPSC-1993-3.1-cln.swf.gz), and run `python replay.py --trace NASA-iPSC-1993-3.1-cln.swf.gz`. The replay verifies the archive SHA-256 before selecting jobs. Run `python replay.py` to compare against exhaustive labeled-job enumeration on 214 small cases. Different integer optimizers may return different schedules of the same cost.
