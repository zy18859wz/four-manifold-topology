module

public import Brunnian.CoveringLink.Axes

/-!
# Surviving copies of the companion

The argument also applies after deleting a subfamily of lifted spheres.
It is enough for the marked word of a single lifted exterior to survive
the deletion map.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits CoverGroups

theorem FitsJ.of_cylinder {A : Four} (P : ProductInputs) (h : Diffeomorphic A.pts cylinder) :
    FitsJ A := by
  obtain ⟨C,J,j,hC,hJ,cl,hj⟩ := P.product
  obtain ⟨S,hS,hcl,hs⟩ := P.sphereUnit J cl
  have st : IsJ 1 J := by
    refine ⟨cl,S,hcl,?_,?_⟩
    · change Diffeomorphic (sphere 4) S.pts
      rw [hS]
    · rw [← hJ]
      exact hs
  exact ((FitsJ.of_isJ st).pullback j hj.1).congr (by rw [hC]; exact h)

theorem excluded_of_essential {ι : Type} [Finite ι] {D : LinkData ι} {A : Four}
    (R : RecognitionInputs) (n : NoEssentialJ A) (a : Emb A D.X)
    (ha : a.Essential) : Excluded D := by
  obtain ⟨j,_,bj⟩ := D.in_open R.link R.shapes.capFace
  obtain ⟨k,bk,_⟩ := D.in_surgery R.basis.surgery R.std
  exact ⟨n.obstructs a ha,n.obstructs (j.comp a) (j.essential_comp a bj.1 ha),
    n.obstructs (k.comp a) (k.essential_comp a bk.1 ha)⟩

namespace BranchedLink
variable {A : Four} {m d : ℕ} [NeZero d] {p : Fin m → ℕ} {i : Fin m}
    {D : LinkData (Fin m)} {b : FreeGroup (Fin m) ≃* D.X.π}
    (B : BranchedLink D b i d)

theorem essential_lifts (hm : 2 ≤ m)
    (hp : ∀ k, 0 < p k) (ha : IncludedGenerator A D.X (b (axisWord p)))
    (h : ¬d ∣ p i) :
    ∃ l : ZMod d → Emb A B.F.X,
      Branched.Lifts d B.q A.pts B.F.X.pts id (fun j => (l j).f) ∧
      ∀ j, (B.j.comp (l j)).Essential := by
  obtain ⟨e,l,hl,he⟩ := B.companion_lifts hm ha
  refine ⟨l,hl,fun j => ⟨e zGen,fun eq => h ?_⟩⟩
  apply (axisClass_eq_one_iff hm hp B.model.order i j).mp
  exact B.l.injective ((he j).symm.trans (eq.trans (map_one B.l).symm))

theorem exclude (R : RecognitionInputs)
    (hm : 2 ≤ m) (hp : ∀ k, 0 < p k)
    (no : NoEssentialJ A) (ha : IncludedGenerator A D.X (b (axisWord p)))
    (h : ¬d ∣ p i) : Excluded B.Λ := by
  obtain ⟨l,_,he⟩ := B.essential_lifts hm hp ha h
  exact excluded_of_essential R no _ (he 0)

theorem deletion_exclude (R : RecognitionInputs)
    (hm : 2 ≤ m) (no : NoEssentialJ A) (ha : IncludedGenerator A D.X (b (axisWord p)))
    {T : Set (SheetLabel i d)} {C : LinkData T} (hc : ∀ t : T, C.u t = B.Λ.u t.val)
    (j : ZMod d) (h : retain T (CoverGroups.axisClass hm p i j) ≠ 1) :
    Excluded C ∧ C.HasBasis := by
  obtain ⟨e,l,_,he⟩ := B.companion_lifts hm ha
  obtain ⟨a,c,_,bc,hs⟩ := B.Λ.deletion_basis R.basis R.std R.shapes B.l B.basis hc
  refine ⟨excluded_of_essential R no (a.comp (B.j.comp (l j))) ⟨e zGen,fun eq => h ?_⟩,
    c,bc⟩
  apply c.injective
  rw [map_one,← hs,← he]
  exact eq

end BranchedLink

theorem retain_singleton_axis_ne {d : ℕ} [NeZero d] {p : Fin 2 → ℕ}
    (hp : ∀ k, 0 < p k) {i : Fin 2} (t : SheetLabel i d) (h : ¬d ∣ p i) :
    retain {t} (CoverGroups.axisClass le_rfl p i t.1) ≠ 1 := by
  obtain ⟨j,k⟩ := t
  apply singleton_axisClass_ne_one hp i k j h
  · exact fun x hx => retain_notMem hx
  · intro n hn
    rw [retain_mem (show (j,k) ∈ ({(j,k)} : Set (SheetLabel i d)) from rfl)]
    intro eq
    have he : (n : ℤ) = 0 := IsMulTorsionFree.zpow_right_injective
      (FreeGroup.of_ne_one (⟨(j,k),rfl⟩ : ↥({(j,k)} : Set (SheetLabel i d))))
      (by simpa only [zpow_natCast,zpow_zero] using eq)
    omega

end Brunnian
