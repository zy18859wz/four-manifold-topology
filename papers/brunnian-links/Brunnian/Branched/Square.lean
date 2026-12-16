module

public import Brunnian.Branched.Guided

/-!
# Injectivity in a pullback square of covers

Two starting paths with the same lifted endpoint in the lower cover
give a loop stabilizing that sheet. If the stabilizer is reflected by
the horizontal map then both paths also end on the same upper sheet.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Function Set
open Path.Homotopic.Quotient

variable {A B E Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace E] [TopologicalSpace Y]

theorem return_iff (p : C(E,Y)) (hp : IsCoveringMap p) {x y : Y} (t : p ⁻¹' {x})
    (α β : Path x y) :
    hp.monodromy (.mk (α.trans β.symm)) t = t ↔
      (hp.monodromy (.mk α) t).val = (hp.monodromy (.mk β) t).val := by
  rw [← Subtype.ext_iff,← (hp.monodromy_bijective (.mk β.symm)).1.eq_iff,
    ← hp.monodromy_trans_apply,← hp.monodromy_trans_apply,
    ← mk_trans,← mk_trans,mk_trans β β.symm,mk_symm,trans_symm,hp.monodromy_refl,id_eq]

theorem lifted_path_value (p : C(E,Y)) (hp : IsCoveringMap p)
    (l : C(B,E)) {s t : B} (γ : Path s t)
    {x y : Y} (δ : Path x y) (h : p (l s) = x)
    (he : ∀ a, p (l (γ a)) = δ a) :
    (hp.monodromy (.mk δ) ⟨l s,h⟩).val = l t := by
  have ht := hp.monodromy_eq_apply_one (e := ⟨l s,h⟩) (γ := δ)
    (Γ := (γ.map l.continuous).toContinuousMap) (funext he) (γ.map l.continuous).source
  exact ht.trans (γ.map l.continuous).target

theorem square_injective [PathConnectedSpace B]
    (f : C(B,A)) (hf : IsCoveringMap f) (p : C(E,Y)) (hp : IsCoveringMap p)
    (j : C(A,Y)) (hi : Injective j) (l : C(B,E)) (he : p.comp l = j.comp f)
    (u : B) (ht : ∀ g : FundamentalGroup A (f u),
      hp.monodromy (FundamentalGroup.map j (f u) g).asHom
        ⟨l u,DFunLike.congr_fun he u⟩ = ⟨l u,DFunLike.congr_fun he u⟩ →
        g ∈ (FundamentalGroup.map f u).range) :
    Injective l := by
  intro s t h
  have eq (a : B) : p (l a) = j (f a) := DFunLike.congr_fun he a
  have hst : f s = f t := hi ((eq s).symm.trans ((congrArg p h).trans (eq t)))
  let α := PathConnectedSpace.somePath u s
  let β := PathConnectedSpace.somePath u t
  let γ := α.map f.continuous
  let δ := (β.map f.continuous).cast rfl hst
  let v : p ⁻¹' {j (f u)} := ⟨l u,eq u⟩
  have hv : hp.monodromy (.mk ((γ.trans δ.symm).map j.continuous)) v = v := by
    rw [Path.map_trans,← Path.map_symm,return_iff]
    exact (lifted_path_value p hp l α _ (eq u) (fun a => eq (α a))).trans
      (h.trans (lifted_path_value p hp l β _ (eq u) (fun a => eq (β a))).symm)
  rw [mk_map] at hv
  have hr := (pointed_image f hf u _).mp
    (ht (FundamentalGroup.fromPath (.mk (γ.trans δ.symm))) hv)
  have hr' := (return_iff f hf ⟨u,rfl⟩ γ δ).mp hr
  exact (lifted_path_value f hf (ContinuousMap.id _) α γ rfl (fun _ => rfl)).symm.trans
    (hr'.trans (lifted_path_value f hf (ContinuousMap.id _) β δ rfl (fun _ => rfl)))

end Brunnian.Branched
