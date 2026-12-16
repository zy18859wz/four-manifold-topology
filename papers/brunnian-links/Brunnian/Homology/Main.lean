module

public import Brunnian.Homology.Meridians
public import Brunnian.Cyclic.Markings
public import Brunnian.Relative.Family

/-!
# The divisor table in Mathlib's integral singular homology

The interior does not contain its original boundary components. As with the
disk exterior, one reads the meridians through the specified inclusion.
For closed surgery they are measured on the product faces of the filling.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set Multiplicative KnotUnits

variable {M N : Four} {m : ℕ} {p : Fin m → ℕ} {K : Tubed M}
    {U D : LinkData (Fin m)}

namespace Integral

theorem along (H : FirstHurewicz) {b : FreeGroup (Fin m) ≃* M.π}
    {a : Fin m → V → V} (j : Emb M N) (hj : Bijective j.π)
    (hx : ExactSpectrum M b p) (hb : ∀ i, Meridian N (a i) (j.π (b (FreeGroup.of i)))) :
    ∀ v : Fin m → M.H₁, (∀ i, FaceGenerator N (a i) (j.integral (v i))) →
    cyclic H M = divisors v p := by
  intro v h
  apply calculate H hx v
  intro i
  let e := ((H.iso M).symm.trans (j.equiv hj).abelianizationCongr).trans (H.iso N)
  apply (Signed.map_iff e).mp
  have eq (w : M.H₁) : e (ofAdd w) = ofAdd (j.integral w) := by
    have t := H.map j ((H.iso M).symm (ofAdd w))
    rw [MulEquiv.apply_symm_apply] at t
    exact congrArg ofAdd t.symm
  rw [eq,show e (H.iso M (homologyBasis b i)) = _ from congrArg
    (fun z => H.iso N ((j.equiv hj).abelianizationCongr z))
    ((H.iso M).symm_apply_apply (homologyBasis b i))]
  exact (h i).signed (hb i) H

theorem generators_along (H : FirstHurewicz) {m : ℕ} {M N : Four}
    {a : Fin m → V → V} {b : FreeGroup (Fin m) ≃* M.π} (j : Emb M N)
    (hb : ∀ i, Meridian N (a i) (j.π (b (FreeGroup.of i)))) :
    ∃ v : Fin m → M.H₁, ∀ i, FaceGenerator N (a i) (j.integral (v i)) := by
  refine ⟨fun i => (H.iso M (homologyBasis b i)).toAdd,?_⟩
  intro i
  rw [H.map j]
  exact (hb i).face_generator H

structure LinkFormula (H : FirstHurewicz) (D : LinkData (Fin m)) (p : Fin m → ℕ) : Prop where
  exterior : Formula H D.X D.u p
  complement : Formula H D.O D.u p
  surgery : Formula H D.Y D.v p
  interior : ∀ {I : Four}, I.pts = int4 D.X.pts →
    ∃ j : Emb I D.X, j.f = id ∧ Bijective j.π ∧
      (∃ v : Fin m → I.H₁, ∀ i, FaceGenerator D.X (D.u i) (j.integral (v i))) ∧
      ∀ v : Fin m → I.H₁, (∀ i, FaceGenerator D.X (D.u i) (j.integral (v i))) →
        cyclic H I = divisors v p

theorem link_formula (H : FirstHurewicz) (h : Spectra D p) : LinkFormula H D p := by
  refine ⟨formula H h.exterior,formula H h.complement,formula H h.surgery,?_⟩
  intro I he
  obtain ⟨j,hj,bj,⟨b,hx,hb⟩,_⟩ := h.interior he
  exact ⟨j,hj,bj,generators_along H j hb,along H j bj hx hb⟩

theorem disk_formula (H : FirstHurewicz) {Z : Four} (h : Relative.Display Z D p) :
    ∃ j : Emb Z D.O, j.f = id ∧ Bijective j.π ∧
      (∃ v : Fin m → Z.H₁, ∀ i, FaceGenerator D.O (D.u i) (j.integral (v i))) ∧
      ∀ v : Fin m → Z.H₁, (∀ i, FaceGenerator D.O (D.u i) (j.integral (v i))) →
        cyclic H Z = divisors v p := by
  obtain ⟨j,b,hj,bj,hx,hb⟩ := h.marked
  exact ⟨j,hj,bj,generators_along H j hb,along H j bj hx hb⟩

theorem restriction (H : FirstHurewicz) (P : PullbackInputs) (j : Emb M N)
    (hj : Bijective j.π) (ho : Orientable M.pts) (v : M.H₁) (d : ℕ) :
    (signed (j.integral v),d) ∈ cyclic H N → (signed v,d) ∈ cyclic H M := by
  rw [mem_cyclic,mem_cyclic]
  intro h
  apply P.detects j hj ho
  have t := H.map j ((H.iso M).symm (ofAdd v))
  rw [MulEquiv.apply_symm_apply] at t
  rw [show j.integral v = (H.iso N (j.hOne ((H.iso M).symm (ofAdd v)))).toAdd from t,
    ofAdd_toAdd,MulEquiv.symm_apply_apply] at h
  exact h

end Integral

theorem theorem_4_4_singular (H : FirstHurewicz) (P : SpectrumInputs)
    (S : Satellite K (axisWord p) U D) (hm : 2 ≤ m) (hp : ∀ i, 0 < p i)
    (h : Hypothesis11 K) : Integral.LinkFormula H D p :=
  Integral.link_formula H (theorem_4_4 P S hm hp h)

end Brunnian
