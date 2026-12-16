module

public import Brunnian.Realization.Prescribed
public import Brunnian.Units.FixedGluing
public import Brunnian.Units.Meridian

/-! # Extending an automorphism across the simply connected summand -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

theorem PiPushout.left_of_subsingleton {A B G : Type} [Group A] [Group B] [Group G]
    {a : A →* G} {b : B →* G} (h : PiPushout (1 : Unit →* A) 1 a b) (t : Subsingleton B) :
    Bijective a := by
  obtain ⟨r,ra,rb⟩ := h.lift (MonoidHom.id A) 1 (by simp)
  have e : a.comp r = MonoidHom.id G := by
    apply h.unique
    · exact fun x => congrArg a (ra x)
    · intro y
      rw [t.elim y 1]
      simp
  exact ⟨(show LeftInverse r a from ra).injective,
    (show RightInverse r a from fun x => DFunLike.congr_fun e x).surjective⟩

namespace Realization
variable {N J X A : Four} {s : ℕ} {f : V → V}

theorem extend_puncture (r : RelativePaste) (cx : X.Closed) (cj : J.Closed)
    (d : SumDiagram J.pts N.pts X.pts)
    (hf : IsDiff f J.pts J.pts) (fix : EqOn f id (d.leftBall '' disk 4)) :
    IsDiff f (punctured J.pts d.leftBall) (punctured J.pts d.leftBall) ∧
    ∃ g, IsDiff g X.pts X.pts ∧
      EqOn (g ∘ d.left) (d.left ∘ f) (punctured J.pts d.leftBall) := by
  obtain ⟨m,c,h⟩ := FixedGluing.puncture_facts standard_round_inputs cj d.first
  have b : IsDiff f (punctured J.pts d.leftBall) (punctured J.pts d.leftBall) := by
    exact hf.sdiff ((image_mono inside_subset).trans
      (Basis.into_region d.first).maps.image_subset)
      ((image_congr (fix.mono (image_mono inside_subset))).trans (image_id _))
  refine ⟨b,r.full cx cx m c d.inl (d.inl.comp b.toIsEmb) (g := id) ?_ ?_⟩
  · rw [image_comp,show f '' int4 (punctured J.pts d.leftBall) = _ from b.image_inside 4]
    exact .id _
  · rw [h]
    exact fun y hy => congrArg d.left (fix (image_mono (Basis.sphere_disk 3) hy)).symm

theorem summand (t : OneHandlebodyGroups) (D : Disks.Parametrized)
    (p : ExcisionInputs) (r : RelativePaste) (m : MorseInputs) (u : Basis.SumGroups)
    (v : 0 < s) (h : IsJ s J) (hn : N.Closed) (sc : Subsingleton N.π)
    (cx : X.Closed) (d : SumDiagram J.pts N.pts X.pts) (α : X.π ≃* X.π) :
    ∃ g, IsDiff g X.pts X.pts ∧ Induces X X g α.toMonoidHom := by
  obtain ⟨A,B,l,k,a,b,e,_,hl,_,bl,bk,ha,_,q⟩ := u J N X h.1 hn cx rfl rfl d
  have ba := q.left_of_subsingleton ⟨fun x y => bk.1 (sc.elim (k.π x) (k.π y))⟩
  let β := pull (a.equiv ba) α
  let γ := (l.equiv bl).symm.trans (β.trans (l.equiv bl))
  obtain ⟨f,hf,i,fix⟩ := prescribed t D p r m v h γ d.first
  obtain ⟨df,g,hg,matchLeft⟩ := extend_puncture r cx h.1 d hf fix
  have e' : A.pts = punctured J.pts d.leftBall := e
  rw [← e'] at df matchLeft
  have j : Induces A A f β.toMonoidHom := by
    refine Induces.restrict_square l bl i df.toIsEmb ?_ ?_
    · rw [hl,id_comp,comp_id]
      exact fun _ _ => rfl
    · intro y
      change (l.equiv bl) (β ((l.equiv bl).symm ((l.equiv bl) y))) = _
      rw [MulEquiv.symm_apply_apply]
      rfl
  refine ⟨g,hg,Induces.extend_square a ba.2 j hg.toIsEmb ?_ (pull_commutes (a.equiv ba) α)⟩
  rw [ha]
  exact matchLeft

end Realization
end Brunnian
