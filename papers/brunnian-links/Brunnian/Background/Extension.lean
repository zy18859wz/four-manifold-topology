module

public import Brunnian.Background.Isotopy
public import Brunnian.Units.Slot

/-! # Relative and disjoint ambient isotopy extension from one support theorem -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

/-- Smooth isotopy extension for compact submanifolds, with support in a
specified open set in the interior. The family may be disconnected and
the source may have boundary. See Hirsch, Differential Topology, Ch. 8 §1. -/
def SupportedExtension : Prop :=
  ∀ {m n : ℕ} {A : Body m} {X : Body n}, A.Compact →
    ∀ {U : Region}, IsOpen U → ∀ {ι : Type} [Finite ι] {F : ι → ℝ × V → V},
    (∀ i, SmoothOn (F i) (TrackSpace A.pts)) →
    (∀ t ∈ Times, Curve.System A.pts (inside n X.pts ∩ U) (Curve.atTime F t)) →
    ∃ C : Region, IsCompact C ∧ C ⊆ inside n X.pts ∩ U ∧
      ∃ H : Motion true X.pts (X.pts \ C),
        ∀ t ∈ Times, ∀ i, ∀ x ∈ A.pts,
          H.F (t,Curve.atTime F 0 i x) = (t,Curve.atTime F t i x)

theorem SupportedExtension.isotopy (p : SupportedExtension) : Curve.IsotopyExtension := by
  intro m n A X ca ι _ F h e
  have q := p (X := X) ca isOpen_univ h
  rw [inter_univ] at q
  exact q e

theorem SupportedExtension.relative (p : SupportedExtension) : KnotUnits.RelativeMotion := by
  intro X A hx ca f h e C cc off
  let F (_ : Unit) := f
  have g (t : ℝ) (ht : t ∈ Times) :
      Curve.System A.pts (inside 4 X.pts ∩ Cᶜ) (Curve.atTime F t) := by
    refine ⟨fun i => ?_,fun _ _ b => (b (Subsingleton.elim _ _)).elim⟩
    rw [Body.int_eq_of_closed hx]
    exact (e t ht).restrict Subset.rfl (fun x hx =>
      ⟨(e t ht).maps hx,fun a => disjoint_left.mp off a ⟨(t,x),⟨ht,hx⟩,rfl⟩⟩)
  obtain ⟨D,cd,s,H,k⟩ := p (X := X) ca cc.isClosed.isOpen_compl (fun _ => h) g
  have j : (1 : ℝ) ∈ Times := right_mem_Icc.mpr zero_le_one
  exact ⟨H.last,Dᶜ,H.diff sdiff_subset,cd.isClosed.isOpen_compl,fun x hc hd => (s hd).2 hc,
    fun _ h => congrArg Prod.snd (H.fixed 1 j _ ⟨h.2,h.1⟩),
    fun x hx => congrArg Prod.snd (k 1 j () x hx)⟩

end Brunnian
