module

public import Brunnian.EdgeCover.Deck

/-!
# Reading a single crossing

A loop based outside the second patch, running in it at every
interior time, reads the tag at its final end if the initial end
has tag one. Its lift is constant in the second frame.
-/

@[expose] public section
noncomputable section
namespace Brunnian.EdgeCover.Charts
open Set Function Topology Filter
open scoped unitInterval

variable {X G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (D : Charts X G) {x : X}

theorem local_lift {p : Path x x} {t : I} (q : I → G) (i : Bool) (h : p t ∈ D.patch i)
    (a : G) (e : ∀ᶠ s in 𝓝 t, D.frame i (p s) * q s = a) :
    ContinuousAt (fun s => D.point (p s) (q s)) t := by
  refine (D.bundle.localTriv i).continuousAt_of_comp_left p.continuous.continuousAt h ?_
  have k : Continuous (fun s => (p s,a)) := p.continuous.prodMk continuous_const
  refine k.continuousAt.congr ?_
  filter_upwards [e] with s hs
  rw [comp_apply,chart]
  exact Prod.ext rfl hs.symm

theorem read_arc (p : Path x x) (g : G) (a : x ∉ D.B)
    (b : ∀ t : I, t ≠ 0 → t ≠ 1 → p t ∈ D.B)
    (l : ∀ᶠ t in 𝓝 (0 : I), D.tag (p t) = 1)
    (r : ∀ᶠ t in 𝓝 (1 : I), t ≠ 1 → D.tag (p t) = g) :
    D.read x (FundamentalGroup.fromPath (.mk p)) = g := by
  let q : I → G := fun t => if t = 1 then g else 1
  have c : Continuous (fun s => D.point (p s) (q s)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases e₀ : t = 0
    · subst t
      apply D.local_lift (p := p) q false _ 1
      · filter_upwards [l,eventually_ne_nhds zero_ne_one] with s hs n
        simp [frame,hs,q,n]
      · exact p.source.symm ▸ (D.cover x).resolve_right a
    by_cases e₁ : t = 1
    · subst t
      apply D.local_lift (p := p) q false _ g
      · filter_upwards [r] with s hs
        by_cases he : s = 1
        · simp [frame,he,q,D.off x a]
        simp [frame,hs he,q,he]
      · exact p.target.symm ▸ (D.cover x).resolve_right a
    apply D.local_lift (p := p) q true (b t e₀ e₁) 1
    filter_upwards [eventually_ne_nhds e₁] with s hs
    simp [frame,q,hs]
  let u : C(I,D.Total) := ⟨_,c⟩
  have u₀ : u 0 = (D.sheet x 1).val := by
    change D.point (p 0) (q 0) = D.point x 1
    simp [q]
  have e := D.covers.monodromy_eq_apply_one (γ := p) (e := D.sheet x 1) (Γ := u) rfl u₀
  change D.index (D.covers.monodromy (.mk p) (D.sheet x 1)).val = _
  rw [e]
  change q 1 = _
  simp [q]

end Brunnian.EdgeCover.Charts
