module

public import Brunnian.Realization.Handle
public import Brunnian.Background.SphereDisks

/-! # Realizations fixing a prescribed summing ball -/

@[expose] public section
noncomputable section
namespace Brunnian.Realization
open Set Function KnotUnits NormalChart

variable {X : Four} {s : ℕ} {a b : V → V}

theorem move_ball (p : Disks.Parametrized) (ha : IsEmb a (disk 4) (int4 X.pts))
    (hb : IsEmb b (disk 4) (int4 X.pts)) :
    ∃ H : Motion true X.pts ∅, MapsTo H.last (b '' disk 4) (a '' disk 4) := by
  have d := p (X := X) (k := 4) (by decide) (by decide) le_rfl isOpen_univ
  rw [inter_univ] at d
  obtain ⟨C,_,_,H,e⟩ := d X.connected_inside (Disks.system_one hb) (Disks.system_one ha)
  refine ⟨H.relax (empty_subset _),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rcases e () with w | ⟨_,_,w⟩
  · exact ⟨x,hx,(w hx).symm⟩
  · refine ⟨mirror x,⟨fun j hj => ?_,(mirror_sum _ _).le.trans hx.2⟩,(w hx).symm⟩
    simp [mirror,show j ≠ 0 by omega,hx.1 j hj]

theorem prescribed (t : OneHandlebodyGroups) (D : Disks.Parametrized)
    (p : ExcisionInputs) (r : RelativePaste) (m : MorseInputs)
    (v : 0 < s) (h : IsJ s X) (α : X.π ≃* X.π) (hb : IsEmb b (disk 4) (int4 X.pts)) :
    ∃ f, IsDiff f X.pts X.pts ∧ Induces X X f α.toMonoidHom ∧ EqOn f id (b '' disk 4) := by
  obtain ⟨f,a,hf,u,ha,fix⟩ := on_double t D p r m v h α
  obtain ⟨H,k⟩ := move_ball D ha hb
  let K := H.symm (empty_subset _)
  have dh := H.diff (empty_subset _)
  have dk := K.diff (empty_subset _)
  refine ⟨K.last ∘ f ∘ H.last,dk.comp (hf.comp dh),?_,?_⟩
  · exact (K.induces_id (empty_subset _)).comp (u.comp (H.induces_id (empty_subset _)))
  · intro y hy
    rw [comp_apply,comp_apply,fix (k hy)]
    exact H.left_last (empty_subset _) ((Basis.into_region hb).maps.image_subset hy)

end Brunnian.Realization
