# Does water convection materially increase axial heat flow through this pipe?

The reported end-to-end temperature difference gives a driving force. Calculating a heat-transfer coefficient also requires a heat flow, a reference area and a definition of the temperatures. Heating a closed tube from above gives a different problem from heating it from below. If the target is radial wall-to-water heat transfer, measure the corresponding wall heat flux and wall-to-bulk temperature difference. An axial end-plate measurement gives a different coefficient. [Original question](https://mathoverflow.net/questions/120435) · [ASHRAE definitions and exterior-cylinder criterion](https://handbook.ashrae.org/Handbooks/F25/SI/f25_ch04/f25_ch04_si.aspx)

For the reported height 0.5 m and diameter/height 0.07, the diameter is 0.035 m. Using the same properties and driving temperature, the stated diameter-based Grashof number 417,200 becomes 1.2163 billion on height. The exterior-curvature test would require diameter/height at least 0.1874. That condition fails, and an exterior correlation does not determine interior heat transport. A sealed model with positive thermal expansion, insulated sides, fixed plate temperatures and heating from above has steady axial Nusselt number 1. The Lean development gives the energy argument, a sufficient stability bound for heating from below, and an example showing how end-contact resistance changes a coefficient inferred from reservoir temperatures. The continuum energy identities and regularity assumptions are stated explicitly. [Formal result and physical assumptions](formal/README.md)

## What a water experiment shows

Zhang and Xia measured water at 40 °C in slender rectangular convection compartments with heat supplied from below. Four measured points in their Figure 2(a) give the following comparison. Values are read from the vector artwork to two or three significant figures. The two aspect ratios are experimental geometries and do not provide an interpolation law for a cylindrical pipe. [Experiment, apparatus and Figure 2](https://doi.org/10.1017/jfm.2023.600)

| Width/height | Measured Rayleigh number | Measured Nusselt number |
|---:|---:|---:|
| 0.05 | 1.12 × 10⁸ | 2.42 |
| 0.10 | 1.10 × 10⁸ | 29.6 |
| 0.05 | 9.99 × 10⁸ | 47.0 |
| 0.10 | 9.90 × 10⁸ | 72.5 |

Near the first pair of Rayleigh numbers, doubling the compartment width coincides with about twelve times as much normalized heat transport. Near the second pair the ratio is about 1.54. Both sets use water at Prandtl number 4.38. Aspect ratio and thermal boundaries therefore matter even before choosing how to model sidewall losses. A separate cylindrical **simulation** at aspect ratio 0.1 and Prandtl number 1 reports Nu = 58 ± 10 at Ra = 10⁹ in Table 1. That comparison illustrates the importance of preserving the fluid properties and enclosure when using a benchmark. [Water measurements](https://doi.org/10.1017/jfm.2023.600) · [Cylindrical numerical benchmark](https://doi.org/10.1073/pnas.1922794117)

## A measurement that can identify the axial coefficient

With matched hot and cold plate temperature magnitudes and a common reference mean temperature, let $P_0=kA\Delta T/H$ be the axial fluid conduction power. The effective fluid coefficient is $h_{ax}=k\,Nu/H$. An electrical input also includes bypass through the wall and losses to the surroundings. When those change on reversing orientation they must be independently bounded. A liquid that remains unstably stratified after the supposed stable reversal would invalidate the reference model.

An instrument designer can take four equally spaced, steady **power magnitudes**, with the cell heated from the top, bottom, bottom and top. Keep the same plate temperature difference in all four runs and allow time to re-equilibrate. Model each power as the common conduction plus background $B_i$ and an additional fluid heat flow $A_f$ in the middle two runs. Allow an orientation-dependent bypass shift of magnitude at most $b$. The contrast $(P_1+P_2-P_0^{obs}-P_3)/2$ cancels a constant or linear background. Its drift error equals minus half the sum of the two second differences of $B$. If those differences each have magnitude at most $c$, the contrast error is at most $c+b$, plus half the sum of the four instrument error bounds.

The sharp calculator also uses the difference between the two middle readings. Write $d=(-P_0^{obs}+2P_1-P_2,-P_1+2P_2-P_3)$. Each component equals the same excess plus an error. If the four instrument bounds are $u_i$, their joint contributions are line segments in directions $(-1,0),(2,-1),(-1,2),(0,-1)$ with respective half-widths $u_i$. Add axis segments for the two drift bounds and a diagonal segment for orientation bias. The resulting centrally symmetric polygon describes every feasible error pair. Intersecting the line $d-(A_f,A_f)$ with this polygon gives the sharp interval or detects inconsistent readings. Each feasible pair of second differences determines a background up to a linear term, so the interval is attainable under these stated bounds. A standard-library checker uses exact rational arithmetic; an independent linear program cross-checks the implementation.

At the example dimensions, taking **illustrative** $k=0.60$ W/(m·K) and $\Delta T=12$ K gives 13.8544 mW per unit of Nu. Distinguishing a 10% enhancement from conduction therefore requires resolving an excess of 1.3854 mW. For synthetic readings 405, 449, 452 and 414 mW with ±0.5 mW instrument bounds, ±0.3 mW per background second difference and ±0.5 mW orientation bias, the simple contrast yields 39.2–42.8 mW in excess or Nu 3.829–4.090 (rounded outward). These readings illustrate the resolution calculation. The source gives no measured power for its pipe.

## Reproduce

Run the following from this directory. The second command requires NumPy and SciPy. The final command uses PyMuPDF to read the publisher's open PDF; it verifies the source hash, axis ticks and marker counts. Its assumed graphical reading tolerance is 0.25 PDF points plus 0.003 log units for axis calibration. The instrument uncertainties of the experiment are separate.

```sh
python validation/calorimetry.py
python validation/check_calorimetry.py
python validation/water_figure.py /path/to/zhang-xia.pdf
```

The independent numerical check includes perfectly linear drift, incompatible readings, and 200 fixed-seed cases with uncertain power. [Published water experiment PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/671DB1F4602341D4F20F566E726A08DF/S0022112023006006a.pdf/heat_transfer_in_a_quasionedimensional_rayleighbenard_convection_cell.pdf)
