import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card

/-! Extraction of the infinite rectangle from a system of finite extension tests. -/
namespace Rectangle
open Finset
variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G]

/-- A predicate on partially specified tuples. Only the entries in s are used. -/
structure Tests (I G : Type) [Fintype I] [DecidableEq I] where
  ok : Finset I → (I → G) → Prop
  localize : ∀ s u v, (∀ i ∈ s, u i = v i) → ok s u → ok s v
  base : ∀ u, ok ∅ u
  visit : ∀ (i : I) (D : Finset (I → G)) (E : Finset G), ∃ t ∉ E,
    ∀ u ∈ D, ∀ s : Finset I, i ∉ s → ok s u → ok (insert i s) (Function.update u i t)

variable (T : Tests I G)
def Valid (B : I → Finset G) : Prop :=
  ∀ s u, (∀ i ∈ s, u i ∈ B i) → T.ok s u

theorem grow (d : G) (B : I → Finset G) (h : Valid T B) (i : I) :
    ∃ C, Valid T C ∧ (∀ j, B j ⊆ C j) ∧ (B i).card < (C i).card := by
  let D := Fintype.piFinset (fun j => insert d (B j))
  obtain ⟨t, ht, visit⟩ := T.visit i D (B i)
  let C := Function.update B i (insert t (B i))
  have hi : C i = insert t (B i) := by simp [C]
  have hj : ∀ j, j ≠ i → C j = B j := fun j hji => Function.update_of_ne hji _ _
  refine ⟨C, ?_, ?_, by rw [hi, card_insert_of_notMem ht]; exact Nat.lt_succ_self _⟩
  · intro s u hu
    by_cases hit : i ∈ s ∧ u i = t
    · let r := s.erase i
      let v : I → G := fun j => if j ∈ r then u j else d
      have old : ∀ j ∈ r, v j ∈ B j := by
        intro j h
        obtain ⟨hne, hs⟩ := mem_erase.mp h
        rw [show v j = u j from if_pos h, ← hj j hne]
        exact hu j hs
      have hv : v ∈ D := by
        apply Fintype.mem_piFinset.mpr
        intro j
        by_cases h : j ∈ r
        · exact mem_insert_of_mem (old j h)
        · simp [v, h]
      have step := visit v hv r (notMem_erase _ _) (h r v old)
      rw [show insert i r = s from insert_erase hit.1] at step
      refine T.localize _ _ _ ?_ step
      intro j hs
      by_cases eq : j = i
      · subst j; simp [hit.2]
      · rw [Function.update_of_ne eq]
        exact if_pos (mem_erase.mpr ⟨eq, hs⟩)
    · apply h
      intro j hs
      have hmem := hu j hs
      by_cases eq : j = i
      · subst j; rw [hi] at hmem
        exact (mem_insert.mp hmem).resolve_left fun e => hit ⟨hs, e⟩
      · rwa [hj j eq] at hmem
  · intro j
    by_cases eq : j = i
    · subst j; rw [hi]; exact subset_insert _ _
    · rw [hj j eq]

theorem sweep (d : G) (B : I → Finset G) (h : Valid T B) (s : Finset I) :
    ∃ C, Valid T C ∧ (∀ j, B j ⊆ C j) ∧ ∀ j ∈ s, (B j).card < (C j).card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨B, h, fun _ => Subset.rfl, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨C,hC,hBC,lt⟩ := ih
    obtain ⟨D,hD,hCD,hlt⟩ := grow T d C hC i
    refine ⟨D,hD,fun j => Subset.trans (hBC j) (hCD j), ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hs
    · exact lt_of_le_of_lt (card_le_card (hBC _)) hlt
    · exact lt_of_lt_of_le (lt j hs) (card_le_card (hCD j))

theorem extract (d : G) :
    ∃ B : I → Set G, (∀ i, (B i).Infinite) ∧
      ∀ u, (∀ i, u i ∈ B i) → T.ok univ u := by
  classical
  let V := {B : I → Finset G // Valid T B}
  have start : Valid T (fun _ => ∅) := by
    intro s u h
    have : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => notMem_empty _ (h i hi)
    rw [this]; exact T.base u
  have nextStep (B : V) : ∃ C : V, (∀ j, B.val j ⊆ C.val j) ∧
      ∀ j, (B.val j).card < (C.val j).card := by
    obtain ⟨C,hC,le,lt⟩ := sweep T d B.val B.property univ
    exact ⟨⟨C,hC⟩,le,fun j => lt j (mem_univ _)⟩
  choose step mono inc using nextStep
  let chain : ℕ → V := Nat.rec ⟨fun _ => ∅, start⟩ (fun _ B => step B)
  have sub (i : I) : Monotone (fun n => (chain n).val i) :=
    monotone_nat_of_le_succ fun n => mono (chain n) i
  have growth (i : I) (n : ℕ) : n ≤ ((chain n).val i).card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (inc (chain n) i))
  refine ⟨fun i => {g | ∃ n, g ∈ (chain n).val i}, ?_, ?_⟩
  · intro i hf
    let N := hf.toFinset.card
    have small : (chain (N+1)).val i ⊆ hf.toFinset := by
      intro g hg
      exact hf.mem_toFinset.mpr ⟨N+1, hg⟩
    exact Nat.not_succ_le_self N (le_trans (growth i (N+1)) (card_le_card small))
  · intro u hu
    change ∀ i, ∃ n, u i ∈ (chain n).val i at hu
    choose n hn using hu
    apply (chain (univ.sup n)).property
    intro i _
    exact sub i (le_sup (f := n) (mem_univ i)) (hn i)

#print axioms Rectangle.extract
end Rectangle

namespace Rectangle
open MeasureTheory Filter
open scoped ENNReal

/-- The last matching step in Section 4. The density formula is needed
only on the projection, while visits apply to the full records.
Here H is the product of the two outer success weights and w is the
density of the middle trial after projection. -/
theorem matchVisits {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (ρ η : Measure Ω) (p : Ω → Y) (H w : Y → ℝ≥0∞)
    (outer middle : Ω → Prop)
    (hp : Measurable p) (hH : Measurable H) (hw : Measurable w)
    (dom : η ≤ ρ) (tilt : η.map p = (ρ.map p).withDensity w)
    (support : ∀ᵐ y ∂(ρ.map p), H y ≠ 0 → w y ≠ 0)
    (positive : 0 < ∫⁻ y, H y ∂(ρ.map p))
    (ends : ∀ᵐ x ∂ρ, H (p x) ≠ 0 → outer x)
    (inside : ∀ᵐ x ∂η, middle x) :
    ∃ x, outer x ∧ middle x := by
  by_contra no
  have zero : ∀ᵐ x ∂η, H (p x) = 0 := by
    filter_upwards [ends.filter_mono (ae_mono dom), inside] with x he hi
    exact Classical.byContradiction fun hn => no ⟨x, he hn, hi⟩
  have mapped : ∀ᵐ y ∂(η.map p), H y = 0 :=
    (ae_map_iff hp.aemeasurable (hH (measurableSet_singleton 0))).mpr zero
  rw [tilt, ae_withDensity_iff hw] at mapped
  have vanishes : H =ᵐ[ρ.map p] fun _ => 0 := by
    filter_upwards [mapped, support] with y hm hs
    exact Classical.byContradiction fun hn => hn (hm (hs hn))
  rw [lintegral_congr_ae vanishes, lintegral_zero] at positive
  exact lt_irrefl _ positive

#print axioms Rectangle.matchVisits
end Rectangle
