import SurfaceConcordance.MoveCore

/-! Maps on fundamental groups for ambient maps defined smoothly only
near a protected region. Compatibility is tested on actual loops. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric CategoryTheory
open scoped Classical
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X Y : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]

def CarriesLoops (j : X → Y) (K : Set X) {x : X} {y : Y}
    (φ : FundamentalGroup X x →* FundamentalGroup Y y) : Prop :=
  ∀ (p : Path x x) (q : Path y y), (∀ r, p r ∈ K) → (∀ r, j (p r) = q r) →
    φ (FundamentalGroup.fromPath ⟦p⟧) = FundamentalGroup.fromPath ⟦q⟧

def Across (j : X → Y) (K : Set X) {x x' : X} {y y' : Y}
    (p : Path x x') (q : Path y y') : Prop :=
  ∀ r, p r ∈ K ∧ j (p r) = q r

variable {j : X → Y} {K : Set X} {x x' x'' : X} {y y' y'' : Y}
    {φ : FundamentalGroup X x →* FundamentalGroup Y y}

theorem Across.trans {p : Path x x'} {r : Path x' x''} {q : Path y y'} {s : Path y' y''}
    (a : Across j K p q) (b : Across j K r s) : Across j K (p.trans r) (q.trans s) := by
  intro t
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact a _
  · exact b _

theorem Across.symm {p : Path x x'} {q : Path y y'} (a : Across j K p q) :
    Across j K p.symm q.symm := fun t => a (unitInterval.symm t)

theorem basedLoop_path (p q : Path x x') :
    basedLoop p q = FundamentalGroup.fromPath ⟦p.trans q.symm⟧ := by
  apply End.ext
  change FundamentalGroupoid.fromPath ⟦p⟧ ≫ inv (FundamentalGroupoid.fromPath ⟦q⟧) = _
  rw [← Groupoid.inv_eq_inv]
  rfl

theorem CarriesLoops.based (h : CarriesLoops j K φ) {p r : Path x x'} {q s : Path y y'}
    (a : Across j K p q) (b : Across j K r s) :
    φ (basedLoop p r) = basedLoop q s := by
  rw [basedLoop_path,basedLoop_path]
  have c := a.trans b.symm
  exact h _ _ (fun t => (c t).1) (fun t => (c t).2)

theorem CarriesLoops.on_map {f : C(S,X)} {g : C(S,Y)} {s : S}
    {φ : FundamentalGroup X (f s) →* FundamentalGroup Y (g s)}
    (h : CarriesLoops j K φ) (sub : range f ⊆ K) (eq : ∀ z, j (f z) = g z)
    (b : FundamentalGroup S s) : φ (FundamentalGroup.map f s b) = FundamentalGroup.map g s b := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
  rw [show b = FundamentalGroup.fromPath ⟦p⟧ from End.ext hp.symm]
  exact h (p.map f.continuous) (p.map g.continuous)
    (fun t => sub (mem_range_self (p t))) (fun t => eq (p t))

theorem map_at_refl (f : C(S,X)) (s : S) :
    surfaceHom f s (Path.refl (f s)) = FundamentalGroup.map f s := by
  apply MonoidHom.ext
  intro k
  apply End.ext
  change 𝟙 _ ≫ (FundamentalGroup.map f s k).asHom ≫ inv (𝟙 _) = _
  simp

theorem CarriesLoops.surface {f : C(S,X)} {g : C(S,Y)} {s : S}
    {φ : FundamentalGroup X (f s) →* FundamentalGroup Y (g s)}
    (h : CarriesLoops j K φ) (sub : range f ⊆ K) (eq : ∀ z, j (f z) = g z) :
    surfaceHom g s (Path.refl (g s)) = φ.comp (surfaceHom f s (Path.refl (f s))) := by
  rw [map_at_refl,map_at_refl]
  exact MonoidHom.ext fun b => (h.on_map sub eq b).symm

theorem CarriesLoops.subgroup {f : C(S,X)} {g : C(S,Y)} {s : S}
    {φ : FundamentalGroup X (f s) →* FundamentalGroup Y (g s)}
    (h : CarriesLoops j K φ) (sub : range f ⊆ K) (eq : ∀ z, j (f z) = g z) :
    surfaceImage g s (Path.refl (g s)) =
      (surfaceImage f s (Path.refl (f s))).map φ := by
  unfold surfaceImage
  rw [h.surface sub eq]
  ext y
  exact ⟨by rintro ⟨x,rfl⟩; exact ⟨_,⟨x,rfl⟩,rfl⟩,by
    rintro ⟨_,⟨x,rfl⟩,rfl⟩; exact ⟨x,rfl⟩⟩

end SurfaceConcordance.Band.Family
