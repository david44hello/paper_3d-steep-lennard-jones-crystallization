-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.All
public import Crystal.Defs.Estimates

/-!
# Estimates along the pressure

Estimates on the two crystals as functions of the pressure, from which the parts of Theorem 1.1
follow. No hypothesis of a main theorem uses them.
-/

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology

namespace PathData

def gap (T : PathData) (p : ℝ) := (T.model p).gF - (T.model p).gH
def denom (T : PathData) (b s p : ℝ) :=
  s * (2 + (Real.sqrt 2) ^ (-s)) / vCell +
    (b*s+3) * (T.model p).P / ((b-1)*s*(T.model p).u)

end PathData

/-- The pressures are defined by first passage. Neither attainment of a
crossing nor its uniqueness is part of those definitions. -/
structure BranchEstimates (b s : ℝ) (D : Branches) (T : PathData) : Prop where
  start : 0 < T.gap 0
  finish : ∃ p : ℝ, 0 < p ∧ T.gap p < 0
  continuous : ContinuousOn T.gap (Set.Ici 0)
  profile : ∃ G : ℝ → ℝ, ∀ p, 0 < p →
    T.gap p = G (T.model p).u ∧ HasDerivAt G (T.slopeU p) (T.model p).u ∧
    0 < T.slopeU p
  inverseScale : ∀ p, 0 < p → 0 < T.denom b s p ∧
    HasDerivAt (fun q => (T.model q).u) (-1 / (T.dilation b s p * T.denom b s p)) p
  first : D.pStar = sInf {p : ℝ | 0 ≤ p ∧ T.gap p ≤ 0}
  axial : ContinuousOn D.axis (Set.Ici 0)
  shape : ∀ p ∈ interior (Set.Ici 0), 0 < deriv D.axis p
  low : D.axis 0 < ideal
  high : ∀ p, 0 < p → T.gap p = 0 → ideal < D.axis p
  second : D.pAx = sInf {p : ℝ | 0 ≤ p ∧ ideal ≤ D.axis p}
  smooth : ∀ p, 0 < p → DifferentiableAt ℝ (T.scale b s) p
  envelope : ∀ p, 0 < p →
    HasDerivAt (fun q => T.gap q / T.scale b s q) (D.vF p - D.vH p) p

def phaseData (b : ℝ) (D : ℝ → Branches) (T : ℝ → PathData) : Prop :=
  ∃ (C : Charts) (c d B p₀ : ℝ), C.valid ∧ Scales c d B p₀ ∧
    ∀ᶠ s : ℝ in atTop, BranchEstimates b s (D s) (T s) ∧
      ∀ p : ℝ, 0 ≤ p → AtPressure b s p (D s) (T s) C ∧
        Estimates C c d B p₀ ((T s).model p)

def denomLead (b s : ℝ) := 2*b^2*s / (vCell*(b-1)) * ideal ^ ((b-1)*s)

/-- Individual leading terms from the shell, stationarity and scaling
calculations, before taking physical pressure and relative volume ratios. -/
structure ScaleLimits (b : ℝ) (D : ℝ → Branches) (T : ℝ → PathData) : Prop where
  pressure : Tendsto (fun s => ((T s).model (D s).pStar).P / normalizedLead b s)
    atTop (𝓝 1)
  conversion : Tendsto (fun s => (T s).dilation b s (D s).pStar / scaleLead b s)
    atTop (𝓝 1)
  volume : Tendsto (fun s => (D s).vF (D s).pStar / ((T s).unitLength (D s).pStar)^3)
    atTop (𝓝 vCell)
  slope : Tendsto (fun s => (T s).slopeU (D s).pStar / ideal ^ (-s)) atTop (𝓝 1)
  inverseSlope : Tendsto (fun s => (T s).denom b s (D s).pStar / denomLead b s)
    atTop (𝓝 1)
  axialPressure : Tendsto (fun s => ((T s).model (D s).pAx).P /
    ((T s).model (D s).pStar).P) atTop (𝓝 1)
  weightRatio : Tendsto (fun s => ((T s).model (D s).pAx).u /
    ((T s).model (D s).pStar).u) atTop (𝓝 b)

end Crystal
