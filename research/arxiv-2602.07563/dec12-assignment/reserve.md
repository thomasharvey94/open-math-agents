# How many minutes should a dispatcher promise?

For planning purchases, see [which improvements achieve each deadline at least cost](invest.md).

Open [the offline planner](coverage.html) in a modern browser. Change a response time, change the allowed absences and try the absences that make a shorter guarantee fail. To replace the example, edit a copy of [response-times.json](response-times.json) and use **Open JSON**. Enter a time for each eligible pair. Omit unavailable pairs. Use unique job and worker names. A person with no listed jobs has no effect. The browser supports up to 20 jobs, 30 workers and 100,000 whole minutes. Use the command line for larger tables. Keep sensitive staffing records local.

## A four-job example

A fictional facilities team must start four inspections at once. The dispatcher learns who is absent before assigning anyone. One person can handle only one inspection. The longest individual response time determines when every job has cover.

| Absences allowed | Best guaranteed response |
| --- | --- |
| 0 | 16 minutes |
| 1 | 19 minutes |
| 2 | 32 minutes |
| 3 or more | Impossible with six people |

At 18 minutes, only Alex and Blair can cover the pump and meter. Losing either leaves one person for two jobs. At 19 minutes Charlie can read the meter, making it possible to cover every single absence. The card for a particular absence shows the fastest assignment in that situation. It can be faster than the overall guarantee.

## Checking a result

Run these commands in this directory with Python 3.10 or later.

~~~sh
python reserve.py response-times.json 1 --verify reserve-certificate.json --absent Alex
python reserve.py response-times.json 2 --save two.json
python reserve.py response-times.json 2 --verify two.json
python test_reserve.py
~~~

Save both the matrix and its certificate after editing in the browser. Supply the same absence count when checking. The verifier reads assignments and a shortage witness directly. It does not run a matching algorithm to verify the certificate. Requesting a dispatch runs a separate matching step. The browser integration test needs Chrome and Python Playwright.

## Why one test per job suffices

At a given deadline let the candidates for a group of jobs be the union of their eligible people. By Hall's marriage theorem, resilience to any $q$ absences is equivalent to every nonempty group having at least its size plus $q$ candidates. Losing at most $q$ people preserves Hall's condition. Conversely, in a deficient group one can remove enough candidates to break it.

For each job, test a matching with $q$ extra copies of that job. Any nonempty group contains a job that can be copied, so these tests imply the margin condition. In reverse, any group of original and copied jobs projects to an ordinary group and contains at most $q$ duplicates. Hall's condition therefore holds in every test. With zero absences a single matching suffices. Each test uses augmenting paths. A failed search returns a group of jobs with too few distinct neighbors, providing a specific counterexample one minute below the claimed optimum. If no deadline works, the shortage uses every eligible pair. Times are nonnegative integers.

[ReserveStaff.lean](ReserveStaff.lean) proves these equivalences using Mathlib's finite Hall theorem. [ReserveDemo.lean](ReserveDemo.lean) proves all four rows directly from the example matrix, for arbitrary integer deadlines. Both use Lean's kernel and standard axioms. Run `bash check_module.sh ReserveDemo` with the pinned project specified by `MATHLIB_PROJECT` and Lean 4.33.1 on your path. The programs are tested implementations. They have no formal refinement proof. Tests include all 4,096 three-job, four-person eligibility graphs at three absence limits, 500 timed cases, and 1,200 browser certificates checked separately in Python.

This is a deterministic staffing extension. It uses supplied times and fixed eligibility. It excludes delays after dispatch, travel between multiple jobs, changes of qualification, tasks that need a team, and any uncertainty beyond the specified absences. A real deployment would need validated times, skills and staffing rules.
