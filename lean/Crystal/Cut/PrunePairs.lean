-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cut.PruneKernel
public import Crystal.Cut.PrunePeriod

/-!
# Energy of a subset of representatives

The energy of a periodic set is a symmetric double sum over representatives. This gives exact
formulas for removing sites, and a lower bound proportional to the number of sites.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect.Pruning
open Filter Topology
open scoped Classical
open Block (Index)

/-- Interaction of a point with all translates of another point, without the point itself. -/
def pairE (W : Potential) (X : Periodic) (x y : Point) : ℝ :=
  ∑' j : Index, if y + X.shift j = x then 0 else W (dist x (y + X.shift j))

/-- Energy per cell of the orbit of a set of representatives. -/
def orbitE (W : Potential) (X : Periodic) (T : Finset Point) : ℝ :=
  ∑ x ∈ T, pointedEnergy W (orbit X T) x

theorem pairE_symm (W : Potential) (X : Periodic) (x y : Point) :
    pairE W X x y = pairE W X y x := by
  unfold pairE
  rw [← (Equiv.neg Index).tsum_eq]
  refine tsum_congr fun j => ?_
  have e : y + X.shift (-j) = x ↔ x + X.shift j = y := by
    rw [shift_neg,← sub_eq_add_neg,sub_eq_iff_eq_add,eq_comm]
  have d : dist x (y + X.shift (-j)) = dist y (x + X.shift j) := by
    rw [shift_neg,dist_comm y,← dist_add_right x (y + -X.shift j) (X.shift j),
      neg_add_cancel_right]
  change (if y + X.shift (-j) = x then 0 else W (dist x (y + X.shift (-j)))) = _
  simp only [e,d]

variable {A : Model} {X : Periodic} {T U : Finset Point}

theorem orbit_sum (ha : A.allowed) (hT : T ⊆ X.reps) (x : Point) :
    Summable fun y : {y // y ∈ orbit X T ∧ y ≠ x} => A.W (dist x y.val) := by
  rcases T.eq_empty_or_nonempty with rfl | hn
  · have : IsEmpty {y // y ∈ orbit X ∅ ∧ y ≠ x} := ⟨fun y => by
      obtain ⟨z,hz,_⟩ := y.property.1
      exact Finset.notMem_empty z hz⟩
    exact summable_empty
  · exact siteSum ha (restrict X T hn hT) x

/-- The energy at a point as a sum over representatives. -/
theorem pointed_pairs (ha : A.allowed) (hT : T ⊆ X.reps) (x : Point) :
    2 * pointedEnergy A.W (orbit X T) x = ∑ y ∈ T, pairE A.W X x y := by
  let S : Set Point := {y | y ∈ orbit X T ∧ y ≠ x}
  let f : Point → ℝ := fun y => A.W (dist x y)
  let e : T × Index → Point := fun p => p.1.val + X.shift p.2
  have inj : Function.Injective e := by
    rintro ⟨y,i⟩ ⟨z,j⟩ h
    obtain ⟨h₁,h₂⟩ := orbit_unique (hT y.property) (hT z.property) h
    exact Prod.ext (Subtype.ext h₁) h₂
  have sm : Summable (S.indicator f) := summable_subtype_iff_indicator.mp (orbit_sum ha hT x)
  have val (p : T × Index) : S.indicator f (e p) =
      if p.1.val + X.shift p.2 = x then 0 else A.W (dist x (p.1.val + X.shift p.2)) := by
    have hp : e p ∈ orbit X T := ⟨p.1.val,p.1.property,p.2,rfl⟩
    split
    next h => exact Set.indicator_of_notMem (fun hs => hs.2 h) _
    next h => exact Set.indicator_of_mem (show e p ∈ S from ⟨hp,h⟩) _
  have supp : Function.support (S.indicator f) ⊆ Set.range e := by
    intro y hy
    obtain ⟨⟨z,hz,j,rfl⟩,_⟩ := Set.mem_of_indicator_ne_zero hy
    exact ⟨(⟨z,hz⟩,j),rfl⟩
  have prod : Summable fun p : T × Index => S.indicator f (e p) := sm.comp_injective inj
  have total : ∑' y : S, f y.val = ∑ y ∈ T, pairE A.W X x y := by
    rw [tsum_subtype S f,← inj.tsum_eq supp,prod.tsum_prod,tsum_fintype,
      ← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun y _ => tsum_congr fun j => ?_
    exact val (y,j)
  unfold pointedEnergy
  rw [mul_div_cancel₀ _ (two_ne_zero)]
  exact total

theorem orbitE_pairs (ha : A.allowed) (hT : T ⊆ X.reps) :
    2 * orbitE A.W X T = ∑ x ∈ T, ∑ y ∈ T, pairE A.W X x y := by
  rw [orbitE,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => pointed_pairs ha hT x

/-- Exact energy change when several representatives are removed. -/
theorem remove_many (ha : A.allowed) (hU : U ⊆ X.reps) (h : T ⊆ U) :
    orbitE A.W X U = orbitE A.W X T +
      ∑ x ∈ U \ T, 2 * pointedEnergy A.W (orbit X T) x + orbitE A.W X (U \ T) := by
  have eU := orbitE_pairs ha hU
  have eT := orbitE_pairs ha (h.trans hU)
  have eD := orbitE_pairs ha (Finset.sdiff_subset.trans hU : U \ T ⊆ X.reps)
  have cross : ∑ x ∈ T, ∑ y ∈ U \ T, pairE A.W X x y =
      ∑ x ∈ U \ T, ∑ y ∈ T, pairE A.W X x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => pairE_symm _ _ _ _
  have split (g : Point → ℝ) : ∑ x ∈ U, g x = ∑ x ∈ U \ T, g x + ∑ x ∈ T, g x :=
    (Finset.sum_sdiff h).symm
  rw [Finset.sum_congr rfl fun x _ => split _,Finset.sum_add_distrib,split,split,cross] at eU
  rw [Finset.sum_congr rfl fun x _ => pointed_pairs ha (h.trans hU) x]
  linarith only [eU,eT,eD]

/-- Exact energy change when one representative is removed. -/
theorem remove_one (ha : A.allowed) (hT : T ⊆ X.reps) {x : Point} (hx : x ∈ T) :
    orbitE A.W X T = orbitE A.W X (T.erase x) + 2 * pointedEnergy A.W (orbit X T) x -
      pairE A.W X x x / 2 := by
  have h := remove_many ha hT (Finset.erase_subset x T)
  have e : T \ T.erase x = {x} := by
    rw [Finset.sdiff_erase_self hx]
  have one := orbitE_pairs ha (Finset.singleton_subset_iff.mpr (hT hx) : {x} ⊆ X.reps)
  rw [Finset.sum_singleton,Finset.sum_singleton] at one
  rw [e,Finset.sum_singleton,pointed_pairs ha ((Finset.erase_subset x T).trans hT)] at h
  rw [pointed_pairs ha hT,← Finset.add_sum_erase T _ hx]
  linarith only [h,one]

/-- Sites within one half of a point. -/
def close (X : Periodic) (T : Finset Point) (x : Point) : Set Point :=
  {y | y ∈ orbit X T ∧ dist x y < 1/2}

theorem close_finite (hT : T ⊆ X.reps) (x : Point) : (close X T x).Finite := by
  have h := (Padded.powers X x 4 (by norm_num)).tendsto_cofinite_zero.eventually
    (gt_mem_nhds zero_lt_one)
  have fin : {y : X.sites | ¬ power 4 (dist x y.val) < 1}.Finite := h
  refine ((fin.image Subtype.val).insert x).subset ?_
  rintro y ⟨hy,hd⟩
  rcases eq_or_ne y x with rfl | hne
  · exact Set.mem_insert _ _
  refine Set.mem_insert_of_mem _ ⟨⟨y,orbit_sites hT hy⟩,not_lt.mpr ?_,rfl⟩
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (dist_pos.mpr hne.symm)
    (by linarith only [hd]) (by norm_num)

theorem close_shift (X : Periodic) (T : Finset Point) (x : Point) (j : Index) :
    (close X T (x + X.shift j)).ncard = (close X T x).ncard := by
  have e : close X T (x + X.shift j) = (· + X.shift j) '' close X T x := by
    ext y
    constructor
    · rintro ⟨hy,hd⟩
      refine ⟨y - X.shift j,⟨?_,?_⟩,sub_add_cancel _ _⟩
      · rw [sub_eq_add_neg,← shift_neg]
        exact orbit_shift hy _
      · rwa [← dist_add_right _ _ (X.shift j),sub_add_cancel]
    · rintro ⟨z,⟨hz,hd⟩,rfl⟩
      exact ⟨orbit_shift hz j,by rwa [dist_add_right]⟩
  rw [e,Set.ncard_image_of_injective _ (add_left_injective _)]

/-- The self interaction through the period is at most a constant. -/
theorem self_upper (ha : A.allowed) (hs : 8 ≤ A.s)
    (large : ∀ j, j ≠ 0 → 1 ≤ ‖X.shift j‖) {x : Point} (hx : x ∈ X.reps) :
    pairE A.W X x x ≤ cubeMass := by
  have hT : {x} ⊆ X.reps := Finset.singleton_subset_iff.mpr hx
  have sep : ∀ y ∈ orbit X {x}, ∀ z ∈ orbit X {x}, y ≠ z → 1 ≤ dist y z := by
    rintro _ ⟨a,ha,i,rfl⟩ _ ⟨c,hc,j,rfl⟩ hne
    rw [Finset.mem_singleton.mp ha,Finset.mem_singleton.mp hc] at hne ⊢
    exact single_sep large x hne
  have h := split_upper (f := fun y => A.W (dist x y)) (N := 1) (β := 1) (orbit_sum ha hT x) ∅
    (fun y hy => absurd hy (Finset.notMem_empty y)) zero_le_one
    (fun y hy hne _ => by
      rw [one_mul]
      exact upper_kern ha hs (sep x (orbit_base (Finset.mem_singleton_self x)) y hy hne.symm))
    (sep_count fun y hy z hz hne => (by norm_num : (1:ℝ)/2 ≤ 1).trans (sep y hy z hz hne))
  have e := pointed_pairs ha hT x
  rw [Finset.sum_singleton] at e
  unfold pointedEnergy at e
  rw [Finset.sum_empty,Nat.cast_one,one_mul,one_mul,zero_add] at h
  linarith only [h,e]

/-- At a site with the largest number of close neighbours, the repulsion of the close
neighbours pays for the attraction of all other sites. -/
theorem crowded_lower (ha : A.allowed) (hs : 8 ≤ A.s) {H : ℝ}
    (hH : ∀ r, 0 < r → r ≤ 1/2 → H ≤ A.W r) (big : A.b * cubeMass ≤ H)
    (hT : T ⊆ X.reps) {x : Point} (hx : x ∈ T)
    (max : ∀ y ∈ T, (close X T y).ncard ≤ (close X T x).ncard) :
    -(A.b * cubeMass) ≤ 2 * pointedEnergy A.W (orbit X T) x := by
  have fin := close_finite hT x
  let F := fin.toFinset
  have hxF : x ∈ F := fin.mem_toFinset.mpr ⟨orbit_base hx,by rw [dist_self]; norm_num⟩
  have card : F.card = (close X T x).ncard := (Set.ncard_eq_toFinset_card _ fin).symm
  have pos : 1 ≤ F.card := Finset.card_pos.mpr ⟨x,hxF⟩
  have hb : 0 ≤ A.b := (zero_lt_one.trans ha.1).le
  have count (E : Finset Point) (hE : (E : Set Point) ⊆ orbit X T) (j : Index) :
      (E.filter (cubeOf · = j)).card ≤ F.card := by
    rcases (E.filter (cubeOf · = j)).eq_empty_or_nonempty with h | ⟨y,hy⟩
    · rw [h,Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨hyE,hyj⟩ := Finset.mem_filter.mp hy
    have sub : ((E.filter (cubeOf · = j) : Finset Point) : Set Point) ⊆ close X T y := by
      intro z hz
      obtain ⟨hzE,hzj⟩ := Finset.mem_filter.mp hz
      exact ⟨hE hzE,cubeOf_close (hyj.trans hzj.symm)⟩
    have h := Set.ncard_le_ncard sub (close_finite hT y)
    rw [Set.ncard_coe_finset] at h
    obtain ⟨z,hz,i,rfl⟩ := hE hyE
    rw [close_shift] at h
    exact h.trans ((max z hz).trans card.ge)
  have low := split_lower (f := fun y => A.W (dist x y)) (N := F.card) (β := A.b)
    (orbit_sum ha hT x) (F.erase x)
    (fun y hy => ⟨(fin.mem_toFinset.mp (Finset.mem_erase.mp hy).2).1,(Finset.mem_erase.mp hy).1⟩)
    hb (fun y _ hne _ => lower_kern ha hs (dist_pos.mpr hne.symm)) count
  have near : ((F.erase x).card : ℝ) * H ≤ ∑ y ∈ F.erase x, A.W (dist x y) := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun y hy => ?_
    obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
    exact hH _ (dist_pos.mpr hne.symm) (fin.mem_toFinset.mp hy).2.le
  rw [Finset.card_erase_of_mem hxF,Nat.cast_sub pos,Nat.cast_one] at near
  have pos' : (0:ℝ) ≤ F.card - 1 := sub_nonneg.mpr (by exact_mod_cast pos)
  have pay := mul_le_mul_of_nonneg_left big pos'
  unfold pointedEnergy
  linarith only [low,near,pay]

/-- The energy of any set of representatives is bounded below by its number of sites. -/
theorem stable (ha : A.allowed) (hs : 8 ≤ A.s) (large : ∀ j, j ≠ 0 → 1 ≤ ‖X.shift j‖) {H : ℝ}
    (hH : ∀ r, 0 < r → r ≤ 1/2 → H ≤ A.W r) (big : A.b * cubeMass ≤ H) :
    ∀ n : ℕ, ∀ T ⊆ X.reps, T.card = n → -(n * (2 * (A.b * cubeMass))) ≤ orbitE A.W X T := by
  intro n
  induction n with
  | zero =>
    intro T _ h
    rw [Finset.card_eq_zero.mp h]
    simp [orbitE]
  | succ n ih =>
    intro T hT h
    obtain ⟨x,hx,max⟩ := Finset.exists_max_image T (fun y => (close X T y).ncard)
      (Finset.card_pos.mp (by omega))
    have rest := ih (T.erase x) ((Finset.erase_subset x T).trans hT)
      (by rw [Finset.card_erase_of_mem hx]; omega)
    have here := crowded_lower ha hs hH big hT hx max
    have self := self_upper ha hs large (hT hx)
    have mass := mul_le_mul_of_nonneg_right ha.1.le cubeMass_nn
    rw [remove_one ha hT hx]
    push_cast
    linarith only [rest,here,self,mass,cubeMass_nn]

/-- Energy released by removing all sites outside a maximal separated set. -/
theorem prune_lower (ha : A.allowed) (hs : 8 ≤ A.s) (large : ∀ j, j ≠ 0 → 1 ≤ ‖X.shift j‖)
    {H t : ℝ} (ht : 1/2 ≤ t) (hH : ∀ r, 0 < r → r ≤ t → H ≤ A.W r) (big : A.b * cubeMass ≤ H)
    (hT : T ⊆ X.reps) (sep : ∀ x ∈ orbit X T, ∀ y ∈ orbit X T, x ≠ y → t ≤ dist x y)
    (cover : ∀ y ∈ X.reps, y ∉ T → ∃ z ∈ orbit X T, dist y z < t) :
    ((X.reps.card : ℝ) - T.card) * (H - 3 * (A.b * cubeMass)) ≤
      orbitE A.W X X.reps - orbitE A.W X T := by
  have one (x : Point) (hx : x ∈ X.reps \ T) :
      H - A.b * cubeMass ≤ 2 * pointedEnergy A.W (orbit X T) x := by
    obtain ⟨hx,hxT⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨z,hz,hd⟩ := cover x hx hxT
    have hne : z ≠ x := by
      rintro rfl
      obtain ⟨y,hy,j,e⟩ := hz
      have h := (orbit_unique (X := X) hx (hT hy) (i := 0) (j := j)
        (by rw [shift_zero,add_zero]; exact e)).1
      exact hxT (h ▸ hy)
    have low := split_lower (f := fun y => A.W (dist x y)) (N := 1) (β := A.b)
      (orbit_sum ha hT x) {z}
      (fun y hy => by rw [Finset.mem_singleton.mp hy]; exact ⟨hz,hne⟩)
      (zero_lt_one.trans ha.1).le
      (fun y _ hne _ => lower_kern ha hs (dist_pos.mpr hne.symm))
      (sep_count fun y hy w hw h => ht.trans (sep y hy w hw h))
    rw [Finset.sum_singleton,Nat.cast_one,one_mul] at low
    have near := hH _ (dist_pos.mpr hne.symm) hd.le
    unfold pointedEnergy
    linarith only [low,near]
  have many := remove_many ha subset_rfl hT
  have card : ((X.reps \ T).card : ℝ) = X.reps.card - T.card := by
    rw [Finset.card_sdiff_of_subset hT,Nat.cast_sub (Finset.card_le_card hT)]
  have sum := Finset.card_nsmul_le_sum _ _ _ one
  have rest := stable ha hs large (fun r h₁ h₂ => hH r h₁ (h₂.trans ht)) big _ (X.reps \ T)
    Finset.sdiff_subset rfl
  rw [nsmul_eq_mul] at sum
  rw [← card]
  linarith only [many,sum,rest]

end Crystal.Defect.Pruning
