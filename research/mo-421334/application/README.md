# When can two Fourier bins decide a vibration threshold?

The source compares the best continuous-band energy concentrations of length-limited signals with those measured on a finite Fourier grid. A related engineering decision is whether a short vibration record exceeds a band-energy threshold. The discrete sum is convenient when a monitor already computes Fourier bins. We tested when it can certify that decision and when the monitor should use the continuous-band calculation. [Original question](https://mathoverflow.net/questions/421334)

Each record has 16 real samples at 12 kHz. We measured the fraction of total frame energy in the positive-frequency band from 2,625 to 3,375 Hz. For a zero-padded transform of length N divisible by 16, the integration interval contains N/16 equally spaced midpoint samples. These are shifted Fourier bins, which can be computed by modulating the frame first. Parseval gives total energy as the sum of squared samples. The exact continuous-band numerator is a quadratic form with the modulated sinc matrix. For real signals its lag k coefficient is cos(πk/2) sin(πk/16)/(πk). The midpoint sum replaces πk in the denominator by N sin(πk/N). Both diagonals are 1/16.

For either input recording, the error in the normalized band fraction is at most the largest absolute row sum of the difference between these two real symmetric matrices. This follows from the Rayleigh bound and holds for **every** nonzero real frame. If the midpoint estimate differs from the threshold by more than that bound, the decision is guaranteed. We enclosed every matrix entry with Arb, converted the bounds to integers on a fixed decimal grid, and computed every frame’s quadratic form using exact integers for the recorded binary64 samples.

The held-out test uses two Case Western Reserve University drive-end accelerometer recordings from a 1,797 rpm motor. Both have seeded 0.007-inch defects. We froze a threshold of 0.226821 using the 90th percentile on the first 3,789 complete frames of the inner-race recording (105). The test includes its remaining 3,790 frames and all 7,660 complete frames of the ball-defect recording (118). The continuous calculation put 4,040 of these 11,450 frames above threshold. This is a comparison of spectral measurement methods. The threshold has no diagnostic interpretation for bearing health. [University recordings IR007_0 and B007_0](https://engineering.case.edu/bearingdatacenter/12k-drive-end-bearing-fault-data) · [Test apparatus](https://engineering.case.edu/bearingdatacenter/apparatus-and-procedures)

| Frequency samples in band | Worst-case bound on energy fraction | Observed largest error | Incorrect decisions without margin | Decisions certified directly | Fallbacks |
|---:|---:|---:|---:|---:|---:|
| 2 | 0.023194 | 0.018139 | 147 | 9,623 | 1,827 |
| 4 | 0.005289 | 0.004200 | 36 | 11,030 | 420 |
| 8 | 0.001295 | 0.001032 | 5 | 11,345 | 105 |
| 16 | 0.000322 | 0.000257 | 0 | 11,430 | 20 |
| 32 | 0.000081 | 0.000065 | 0 | 11,447 | 3 |
| 64 | 0.000021 | 0.000017 | 0 | 11,449 | 1 |

The bounds and observed maxima in the table are rounded upward. Every certified decision agreed with the continuous calculation. On these recordings, four bins passed 96.3% of frames directly and eight passed 99.1%. The bound uses the error matrix for arbitrary waveforms, whose behavior can differ from that of each matrix's optimal taper.

Download the two MATLAB files to a local directory as `105.mat` and `118.mat`. With NumPy, SciPy and python-flint installed, run `python bearing.py /path/to/recordings` from this directory. The script verifies both source checksums and independently checks the discrete quadratic form against an explicit complex frequency sum on eight frames. The numerical comparison uses the original recorded samples and does not simulate new vibration data.
