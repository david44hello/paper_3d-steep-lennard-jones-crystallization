-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.SiteSums

/-! The enthalpies written with squared lengths agree with the enthalpies of the site positions. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Crystal.Pure

/-- The balancing pressures agree. -/
theorem Pn_eq_Ppow (b s u : ℝ) : Pn b s u = Crystal.Branch.Ppow b s u := rfl

/-- The end points of the range of `u` agree. -/
theorem umax_eq (b s : ℝ) : umax b s = Crystal.Branch.umax b s := rfl

theorem volH_eq (z : R2) : volH z = Crystal.Branch.hcpVol z := rfl

/-- With equal spacings the HCP volume is the FCC volume. -/
theorem volF_eq {z : ℝ} (hz : 0 ≤ z) : volF z = Crystal.Branch.hcpVol (z, z) := by
  have h2 : √2*√2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h20 : √2 ≠ 0 := by positivity
  have h30 : √3 ≠ 0 := by positivity
  have h : √(z^2 - z^2/3) = z*(√2/√3) := by
    rw [show z^2 - z^2/3 = z^2*(2/3) by ring, Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz,
      Real.sqrt_div (by norm_num)]
  simp only [volF, Crystal.Branch.hcpVol, Crystal.Branch.hcpH]
  rw [h]
  field_simp
  linear_combination (-z^3)*h2

theorem norm_rpow_sq {x : ℝ} (hx : 0 ≤ x) (σ : ℝ) : x^(-σ) = (x^2)^(-σ/2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; push_cast; ring

/-- The FCC enthalpy in squared lengths is the enthalpy of the FCC sites. -/
theorem HF_eq {b s z : ℝ} (hb : 1 < b) (hs : 3 < s) (hz : 0 < z) (u : ℝ) :
    HF b s u z =
      Crystal.Branch.H2 .F (Crystal.Branch.Wpow b s u) (Crystal.Branch.Ppow b s u) (z, z) := by
  have h : ∀ i : Ix, Crystal.Branch.Wpow b s u ‖Crystal.Branch.pt .F (z, z) i.1‖ =
      (qF i*z^2)^(-(b*s)/2) - u*(qF i*z^2)^(-s/2) := fun i => by
    rw [Crystal.Branch.Wpow, norm_rpow_sq (norm_nonneg _), norm_rpow_sq (norm_nonneg _), fcc_length]
  have h1 := summable_F (σ := b*s) (by nlinarith) hz
  have h2 := summable_F hs hz
  have h3 : ∑' i : Ix, Crystal.Branch.Wpow b s u ‖Crystal.Branch.pt .F (z, z) i.1‖ =
      (∑' i : Ix, (qF i*z^2)^(-(b*s)/2)) - u*∑' i : Ix, (qF i*z^2)^(-s/2) := by
    rw [tsum_congr h, h1.tsum_sub (h2.mul_left u), tsum_mul_left]
  rw [HF, SF, SF, volF_eq hz.le, Pn_eq_Ppow, Crystal.Branch.H2]
  linear_combination (-1/2:ℝ)*h3

/-- The HCP enthalpy in squared lengths is the enthalpy of the HCP sites. -/
theorem HH_eq {b s : ℝ} {z : R2} (hb : 1 < b) (hs : 3 < s) (hz : z ∈ Adm) (u : ℝ) :
    HH b s u z =
      Crystal.Branch.H2 .H (Crystal.Branch.Wpow b s u) (Crystal.Branch.Ppow b s u) z := by
  have h : ∀ i : Ix, Crystal.Branch.Wpow b s u ‖Crystal.Branch.pt .H z i.1‖ =
      (ell (aH i) (bH i) z)^(-(b*s)/2) - u*(ell (aH i) (bH i) z)^(-s/2) := fun i => by
    rw [Crystal.Branch.Wpow, norm_rpow_sq (norm_nonneg _), norm_rpow_sq (norm_nonneg _),
      hcp_length hz]
  have h1 := summable_H (σ := b*s) (by nlinarith) hz
  have h2 := summable_H hs hz
  have h3 : ∑' i : Ix, Crystal.Branch.Wpow b s u ‖Crystal.Branch.pt .H z i.1‖ =
      (∑' i : Ix, (ell (aH i) (bH i) z)^(-(b*s)/2)) -
        u*∑' i : Ix, (ell (aH i) (bH i) z)^(-s/2) := by
    rw [tsum_congr h, h1.tsum_sub (h2.mul_left u), tsum_mul_left]
  rw [HH, SH, SH, volH_eq, Pn_eq_Ppow, Crystal.Branch.H2]
  linear_combination (-1/2:ℝ)*h3

end Crystal.Pure
