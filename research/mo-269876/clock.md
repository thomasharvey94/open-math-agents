# Recovery at a deadline and at the next reading

Suppose a signal can be good or in outage. Use a time-homogeneous two-state Markov model with stationary outage probability 1/5 and a factor 1/2 decay of dependence per unit time. If π=(4/5,1/5), its transition probabilities are

    K(t)ᵢⱼ = πⱼ + 2^(−t)(1{i=j}−πⱼ).

This is a Markov semigroup: the stationary projection Π (both rows π) satisfies Π²=Π, and K(t)=Π+2^(−t)(I−Π). Starting in outage, the probability of recovery by observation at time t, meaning the signal is good at that instant, is (4/5)(1−2^(−t)). Temporary recovery before t followed by renewed outage is a different event.

Consider two logging schedules, both with mean gap two units. Under the first, every gap is two. Under the second, independently of everything else, each new gap is one or three with equal probability.

| Prediction after an outage reading | Exact probability of a good signal |
|---|---:|
| At a fixed deadline two units later, under either logging schedule | 3/5 = 60% |
| At the next reading for the one-or-three schedule, before learning the gap | 11/20 = 55% |

For the irregular schedule, the next-reading probability is the average of the one-unit (2/5) and three-unit (7/10) probabilities. Applying the transition matrix at the *average gap* gives the wrong next-reading probability, even though frequency fitting on a sufficiently long, representative trace is appropriate for that prediction. Conversely, substituting the pooled probability for a two-unit deadline understates recovery by five percentage points.

For example, a system could require at least a 57.5% probability of a good signal at a two-unit inspection before deferring a backup action. The fixed-deadline model meets that illustrative threshold; the next-reading model answers a different question and falls below it. This example was chosen for transparent arithmetic. No six-month signal measurements were supplied. Run [the exact replay](clock.py) with `python clock.py`.
