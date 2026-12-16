module

public import Brunnian.Branched.Detection
public import Brunnian.Branched.Ordinary
public import Brunnian.Cyclic.Closed

/-!
# The lifted product framing

Reparametrize the filled handles by the boundary-fixing diffeomorphisms
obtained during collar straightening. This displays the full power formula
in product coordinates and retains the individual meridian values and the
based power of the core.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function CoverGroups Branched

namespace BranchedLink

variable {ι : Type} [DecidableEq ι] {D : LinkData ι}
    {b : FreeGroup ι ≃* D.X.π} {i : ι} {d : ℕ} [NeZero d] (B : BranchedLink D b i d)

def liftSystem : FullSystem D i d B.q where
  F := B.F
  branch := B.model
  sheets k := by
    refine ⟨fun j => other_cap B.F ⟨some (j,k),by simp⟩,?_,?_,?_⟩
    · intro j z hz
      have h := B.tubes.formula (j,k) z hz
      rw [B.same] at h
      exact h
    · intro j l hjl
      exact B.F.tubes.disjoint (fun e => hjl (congrArg Prod.fst (Option.some.inj e)))
    · intro x hx
      simpa only [B.same] using B.tubes.full k x hx.1

theorem surgery_rechart (H : Basis.Shapes) {e : V → V}
    (he : IsDiff e handle handle) (fix : EqOn e id (bd4 handle)) :
    ∃ v p, Surgery B.F.Y.pts B.Λ.Y.pts (B.F.v none ∘ e) v p := by
  obtain ⟨v,p,op⟩ := B.surgery.operate
  refine ⟨v,p,⟨fun _ => op.emb.comp he.toIsEmb,
    fun _ _ ne => False.elim (ne (Subsingleton.elim _ _))⟩,op.new,?_,?_⟩
  · rw [drill_single,drill_single,image_comp,he.image_inside 4]
    exact op.outside
  · intro _ z hz
    change p (B.F.v none (e z)) = v z
    rw [fix (H.handleFace.symm ▸ hz)]
    exact op.seamEq () z hz

theorem surgery_cover_product [Finite ι] (H : Branched.Inputs) :
    ∃ (j : Emb D.X D.Y) (P : Cover B.F.Y D.Y) (χ : D.Y.π →* CyclicGroup d)
        (x : B.F.Y.π) (u v p : V → V),
      Bijective j.π ∧ (∀ k, EqOn (j.f ∘ D.u k) (D.v k) seam) ∧
      χ (j.π (b (FreeGroup.of i))) = Multiplicative.ofAdd 1 ∧
      (∀ k, k ≠ i → χ (j.π (b (FreeGroup.of k))) = 1) ∧
      P.Degree d ∧ P.π.range = χ.ker ∧ P.π x = j.π (b (FreeGroup.of i)) ^ d ∧
      Represents B.F.Y u x ∧ Surgery B.F.Y.pts B.Λ.Y.pts u v p ∧
      (∀ z ∈ handle, P.f (u z) = D.v i (normalPower d z)) ∧
      (∀ t, ∃ w : V → V, IsDiff w handle handle ∧ EqOn w id (bd4 handle) ∧
        ∀ z ∈ handle, P.f (B.F.v (some t) (w z)) = D.v t.2.val z) ∧
      (∀ x ∈ drill handle B.F.Y.pts B.F.v, D.p (P.f x) = B.q (B.F.p x)) := by
  obtain ⟨C⟩ := B.liftSystem.ordinary H
  let B' : BranchedLink D b i d := { B with surgery :=
    ⟨C.P,C.degree,C.exterior,(fun _ hz => C.seamEq H.shapes none hz),
      (fun t _ hz => C.seamEq H.shapes (some t) hz),B.surgery.operate⟩ }
  obtain ⟨j,hj,hj₁,hj₂,hj₃⟩ := D.in_surgery H.surgery H.standard
  obtain ⟨l,hl,hl₁,hl₂,hl₃⟩ := B.F.in_surgery H.surgery H.standard
  obtain ⟨P,he,hp⟩ := B'.commuting_cover j l hj₂ hj₃ hl₂ hl₃
  obtain ⟨χ,hχ,hr,hx⟩ := B'.surgery_character j l hj hl.2 P hp
  obtain ⟨v,p,op⟩ := B.surgery_rechart H.shapes (C.charts none).1 (C.charts none).2
  have eq : EqOn (B.F.v none ∘ C.e none) (B.F.v none) seam :=
    fun _ hz => congrArg (B.F.v none) ((C.charts none).2 (H.shapes.handleFace.symm ▸ hz))
  have zero (k : ι) (ne : k ≠ i) : χ (j.π (b (FreeGroup.of k))) = 1 := by
    rw [← MonoidHom.mem_ker,← hr]
    have a : b (FreeGroup.of k) ∈ B'.p.π.range := by
      rw [B'.range]
      simp [character_apply_ne _ _ ne]
    obtain ⟨r,hr⟩ := a
    exact ⟨l.π r,(hp r).trans (congrArg j.π hr)⟩
  exact ⟨j,P,χ,_,_,v,p,hj,hj₁,hχ,zero,P.degree_of_character B.model.order hχ hr,hr,hx,
    ((((B.marked none).map l).congr ((hl₁ none).trans eq.symm)).tubeWord H.standard
      (Basis.into_region op.emb)).represents H.circle,op,
    fun z hz => by rw [he]; exact C.full none z hz,
    fun t => ⟨C.e (some t),(C.charts _).1,(C.charts _).2,
      fun z hz => by rw [he]; exact C.full (some t) z hz⟩,
    fun x hx => by rw [he]; exact (C.exterior x hx).2⟩

end BranchedLink

end Brunnian
