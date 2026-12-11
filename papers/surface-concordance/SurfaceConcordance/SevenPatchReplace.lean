import SurfaceConcordance.SevenPatchFamily

/-! If all new and old points of a modification lie in a region missed
by the band charts, it can be performed once for the entire family. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S W : Type*} [TopologicalSpace S] [TopologicalSpace W]
    [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]
    [ChartedSpace (Euc 2) S] [T2Space S] {f F : C(S,W)}

/-- The same replacement at every index, with the same parametrization
of every band and hence the same ordered double pairs. -/
theorem replace_family (B : ℕ+ → Patch f)
    (disj : Pairwise fun i k => Disjoint (range (B i).P) (range (B k).P))
    (sm : ∀ n, (B n).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (eF : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F)
    (V : Set W) (outside : ∀ y, F y ≠ f y → f y ∈ V ∧ F y ∈ V)
    (avoid : ∀ i, Disjoint (range (B i).P) V) :
    ∃ (B' : ℕ+ → Patch F)
      (disj' : Pairwise fun i k => Disjoint (range (B' i).P) (range (B' k).P))
      (sm' : ∀ n, (B' n).Smooth),
      (∀ n, (B' n).j = (B n).j ∧ (B' n).P = (B n).P ∧ (B' n).active = (B n).active) ∧
      (∀ L x, F x = f x → member B' L disj' sm' eF x = member B L disj sm ef x) ∧
      (∀ L R z, F z.1 = f z.1 →
        (track B' L R disj' sm' eF).map z = (track B L R disj sm ef).map z) ∧
      (∀ L R z, F z.1 ≠ f z.1 →
        (track B' L R disj' sm' eF).map z = (F z.1,z.2) ∧
        (track B L R disj sm ef).map z = (f z.1,z.2)) := by
  have inj : InjOn (@id W) Vᶜ := fun _ _ _ _ e => e
  have loc : ∀ x ∈ Vᶜ, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (@id W) x :=
    fun x _ => (Diffeomorph.refl (𝓡 4) W ∞).isLocalDiffeomorph x
  have eq : EqOn F (id ∘ f) (f ⁻¹' Vᶜ) :=
    fun y hy => by_contra fun n => hy (outside y n).1
  have no : F ⁻¹' (id '' Vᶜ) ⊆ f ⁻¹' Vᶜ := by
    rw [image_id]
    intro y hy
    by_cases h : F y = f y
    · exact (show f y ∉ V from h ▸ (show F y ∉ V from hy))
    · exact (hy (outside y h).2).elim
  have sub (n) : range (B n).P ⊆ Vᶜ := fun _ hy => Set.disjoint_left.mp (avoid n) hy
  let T := transfer B id Vᶜ inj loc eq no sub
  have keep (L R : Finset ℕ+) (x : S) (h : F x = f x) (r : I) :
      draw T L R (x,r) = draw B L R (x,r) := by
    by_cases hx : f x ∈ Vᶜ
    · exact transfer_draw id Vᶜ inj loc eq no B sub L R x hx r
    have a := draw_outside id Vᶜ inj loc eq no B sub L R x hx r
    exact a.1.trans (h.trans a.2.symm)
  refine ⟨T,transfer_disjoint id Vᶜ inj loc eq no B sub disj,
    transfer_smooth id Vᶜ inj loc eq no B sub sm,fun _ => ⟨rfl,rfl,rfl⟩,
    fun L x h => keep L L x h 0,fun L R z h => Prod.ext (keep L R z.1 h z.2) rfl,?_⟩
  intro L R z h
  have a := draw_outside id Vᶜ inj loc eq no B sub L R z.1
    (fun e => e (outside _ h).1) z.2
  exact ⟨Prod.ext a.1 rfl,Prod.ext a.2 rfl⟩

end SurfaceConcordance.Band.Family
