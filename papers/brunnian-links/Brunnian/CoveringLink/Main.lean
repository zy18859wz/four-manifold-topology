module

public import Brunnian.CoveringLink.Components
public import Brunnian.CoveringLink.Replacement

/-!
# Proposition 4.1

The normal power map and every coordinate on the branch tube can be
prescribed. The first part uses only cyclicity of the companion group.
The smooth negative statements use (1.1) separately.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits CoverGroups

variable {m d : ℕ} {p : Fin m → ℕ} {i : Fin m} {M : Four} {K : Tubed M}
    {U D : LinkData (Fin m)} {b : FreeGroup (Fin m) ≃* D.X.π}

theorem Satellite.cyclic_branch (S : Satellite K (axisWord p) U D)
    (H : Branched.Models) (R : RecognitionInputs) (A : AvoidanceInputs)
    (hm : 2 ≤ m) (hp : ∀ k, 0 < p k) (i : Fin m) (hd : 2 ≤ d) :
    ∃ v q, CyclicBranched (D.u i) v q d := by
  have hm' : 2 ≤ Nat.card (Fin m) := by simpa using hm
  exact cyclic_branched_exists H (D.tubes.emb i)
    (S.branch_handle R A hm' (.axis hm hp) i) hd

variable [NeZero d]

/-- Information about the full preimage of the nonbranch components.
Labels record one sheet and one component different from i. -/
structure CoveringLinkConclusion (K : Tubed M) (p : Fin m → ℕ) (i : Fin m)
    (d : ℕ) [NeZero d] (L : LinkData (SheetLabel i d)) : Prop where
  count : Nat.card (SheetLabel i d) = d * (m - 1)
  spheres : SphereSystem L.L (sphere 4)
  topological : Unlinked false L.L
  meridians : ∃ b : FreeGroup (SheetLabel i d) ≃* L.O.π, MeridianBasis L.O L.u b
  smooth : Hypothesis11 K → (Unlinked true L.L ↔ d ∣ p i)
  obstruction : Hypothesis11 K → ¬d ∣ p i → Excluded L
  singletons : Hypothesis11 K → m = 2 → ¬d ∣ p i → ∀ t, ExoticComponent (L.L t)

theorem Satellite.covering_link (S : Satellite K (axisWord p) U D)
    (P : TheoremAInputs) (H : Branched.Inputs)
    (hm : 2 ≤ m) (hp : ∀ k, 0 < p k) (h : Nonempty (K.ext.π ≃* Zed))
    (ha : IncludedGenerator K.ext D.X (b (axisWord p))) (B : BranchedLink D b i d) :
    CoveringLinkConclusion K p i d B.Λ := by
  let R := P.recognition
  let Q := P.satellite
  obtain ⟨C⟩ := branched_exists H S.b S.basis (S.unlink.handle R i) B.model.order
  obtain ⟨g,_,⟨F⟩⟩ := S.lift_comparison H R Q h C B
  have ht : Unlinked false B.Λ.L := ⟨F.reference,F.unlink H S.unlink,F.isotopy H Q S.unlink⟩
  have no (hk : Hypothesis11 K) := hk.obstruction P.essential
  have ex (hk : Hypothesis11 K) := B.exclude R hm hp (no hk) ha
  refine ⟨?_,B.Λ.system R.basis.belt_model,ht,B.Λ.open_basis R.link R.shapes.capFace
    B.hasBasis,?_,ex,?_⟩
  · rw [Nat.card_eq_fintype_card,card_sheetLabel_fin]
  · intro hk
    rw [unlinked_iff B.Λ.subset]
    exact ⟨fun hu => by_contra fun hn => (ex hk hn).not_spanned R hu,
      S.lifted_unlink H R Q P.avoidance h hm hp B⟩
  · intro hk he
    subst m
    exact B.component_knots R hp (no hk) ha ht

/-- Proposition 4.1 for an arbitrary supplied branched covering. Neither
a choice of basis nor a labeling of the lifts is assumed. -/
theorem proposition_4_1 (P : TheoremAInputs) (H : Branched.Inputs)
    (S : Satellite K (axisWord p) U D) (hm : 2 ≤ m) (hp : ∀ k, 0 < p k)
    (h : Nonempty (K.ext.π ≃* Zed)) {v q : V → V}
    (a : CyclicBranched (D.u i) v q d) :
    ∃ (c : FreeGroup (Fin m) ≃* D.X.π) (B : BranchedLink D c i d),
      MeridianBasis D.X D.u c ∧ IncludedGenerator K.ext D.X (c (axisWord p)) ∧
      B.q = q ∧ B.F.u none = v ∧ CoveringLinkConclusion K p i d B.Λ := by
  let Q := P.satellite
  obtain ⟨c,hc,ha⟩ := S.companion_group Q.axis Q.surgery Q.cut h
  have hm' : 2 ≤ Nat.card (Fin m) := by simpa using hm
  have hE := S.branch_handle P.recognition P.avoidance hm' (.axis hm hp) i
  obtain ⟨B,hq,hv⟩ := branched_of_map H c hc hE a
  exact ⟨c,B,hc,ha,hq,hv,S.covering_link P H hm hp h ha B⟩

/-- The example following Proposition 4.1, branching over either component. -/
theorem double_cover_example (P : TheoremAInputs) (H : Branched.Inputs)
    {U D : LinkData (Fin 2)} (S : Satellite K (axisWord (fun _ : Fin 2 => 1)) U D)
    (h : Hypothesis11 K) (i : Fin 2) :
    ∃ (c : FreeGroup (Fin 2) ≃* D.X.π) (B : BranchedLink D c i 2),
      Nat.card (SheetLabel i 2) = 2 ∧ ∀ t, ExoticComponent (B.Λ.L t) := by
  obtain ⟨v,q,a⟩ := S.cyclic_branch H.toModels P.recognition P.avoidance le_rfl
    (fun _ => Nat.one_pos) i (d := 2) le_rfl
  obtain ⟨c,B,_,_,_,_,t⟩ := proposition_4_1 P H S le_rfl (fun _ => Nat.one_pos) h.2.1 a
  exact ⟨c,B,t.count,t.singletons h rfl (by decide)⟩

end Brunnian
