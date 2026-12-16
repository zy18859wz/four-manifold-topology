module

public import Brunnian.Background.Enclose
public import Brunnian.Bing.Bicollars

/-!
# Simple connectivity after removing a family of embedded disks

For each compact set in the complement choose an enclosing coordinate
ball around the removed disk, avoiding the compact set. The punctured
ambient manifold is then a simply connected subset containing that set.
Iterate in the open manifolds obtained after each removal.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits Topology
variable {ι : Type} {V₀ : Region} {f : V → V}

theorem inside_remove (h : int4 V₀ = V₀) {K : Region} (k : IsClosed K) :
    int4 (V₀ \ K) = V₀ \ K := by
  refine Subset.antisymm inside_subset fun x hx => ⟨hx,?_⟩
  apply (h.ge hx.1).2.localize k.isOpen_compl hx.2
  ext z
  exact ⟨fun a => ⟨a,a.2⟩,fun a => a.1⟩

theorem simple_remove_disk (D : Disks.Parametrized)
    (p : ExcisionInputs) (h₃ : SimplyConnectedSpace ↥(sphere 3))
    (o : int4 V₀ = V₀) (sc : IsSimplyConnected V₀) (hb : IsEmb f (disk 3) V₀) :
    IsSimplyConnected (V₀ \ f '' disk 3) := by
  obtain ⟨X,hX⟩ := body_of_path (SphericalCharts.of_inside (by decide : 1 ≤ 4)
    (by decide) o) sc.isPathConnected
  subst V₀
  apply simply_connected_of_compact
  intro K s c
  obtain ⟨a,ha,hb',k⟩ := enclose_three_ball D o hb c
    (disjoint_left.mpr fun _ h => (s h).2)
  obtain ⟨A,j,e,_,b⟩ := puncture_inclusion h₃ p ha
  let _ := sc.simplyConnectedSpace
  have z : Subsingleton X.π := inferInstanceAs (Subsingleton (FundamentalGroup X.pts X.base))
  refine ⟨A.pts,?_,?_,Body.simple_of_group (A := A) ⟨fun x y => b.1 (z.elim _ _)⟩⟩
  · rw [e]
    exact fun _ h => ⟨(s h).1,fun v => disjoint_left.mp k h (image_mono inside_subset v)⟩
  · rw [e]
    exact sdiff_subset_sdiff_right hb'

theorem simple_remove_disks (D : Disks.Parametrized)
    (p : ExcisionInputs) (h₃ : SimplyConnectedSpace ↥(sphere 3))
    (o : int4 V₀ = V₀) (sc : IsSimplyConnected V₀) {b : ι → V → V}
    (hb : Curve.System (disk 3) V₀ b) {s : Set ι} (hs : s.Finite) :
    IsSimplyConnected (V₀ \ ⋃ i ∈ s, b i '' disk 3) := by
  induction s,hs using Set.Finite.induction_on with
  | empty => simpa using sc
  | @insert i s hi hs ih =>
    have cl : IsClosed (⋃ j ∈ s, b j '' disk 3) :=
      hs.isClosed_biUnion (fun j _ =>
        ((Relative.compact_disk _).image_of_continuousOn (hb.emb j).smooth.continuousOn).isClosed)
    have e : V₀ \ (⋃ j ∈ insert i s, b j '' disk 3) =
        (V₀ \ ⋃ j ∈ s, b j '' disk 3) \ b i '' disk 3 := by
      rw [biUnion_insert]
      ext z
      simp only [mem_sdiff,mem_union,not_or]
      tauto
    rw [e]
    refine simple_remove_disk D p h₃ (inside_remove o cl) ih
      ((hb.emb i).restrict Subset.rfl fun x hx => ⟨(hb.emb i).maps hx,?_⟩)
    intro h
    obtain ⟨j,hj,a⟩ := mem_iUnion₂.mp h
    exact disjoint_left.mp (hb.disjoint (show i ≠ j from fun e => hi (e ▸ hj))) ⟨x,hx,rfl⟩ a

theorem Bing.simple_outside [Finite ι] (D : Disks.Parametrized)
    (p : ExcisionInputs) (h₃ : SimplyConnectedSpace ↥(sphere 3))
    (h₄ : SimplyConnectedSpace ↥(sphere 4)) (X : Four) (b : ι → V → V)
    (hx : X.pts = sphere 4 \ ⋃ i, b i '' sphere 2)
    (hb : ∀ i, IsEmb (b i) (disk 3) (sphere 4))
    (d : Pairwise (fun i j => Disjoint (b i '' disk 3) (b j '' disk 3))) :
    IsSimplyConnected (outside X (fun i => b i '' disk 3)) := by
  have s := simple_remove_disks D p h₃ sphere4_interior h₄ (b := b) ⟨hb,d⟩ finite_univ
  have eq : Subtype.val '' outside X (fun i => b i '' disk 3) =
      sphere 4 \ ⋃ i ∈ (univ : Set ι), b i '' disk 3 := by
    ext x
    constructor
    · rintro ⟨y,h,rfl⟩
      exact ⟨(hx.le y.property).1,fun e => by
        obtain ⟨i,_,a⟩ := mem_iUnion₂.mp e
        exact h i a⟩
    · intro h
      have m (i : ι) : x ∉ b i '' disk 3 := fun e => h.2 (mem_iUnion₂.mpr ⟨i,trivial,e⟩)
      have a : x ∈ X.pts := hx.ge ⟨h.1,fun e => by
        obtain ⟨i,hi⟩ := mem_iUnion.mp e
        exact m i (image_mono (Basis.sphere_disk 2) hi)⟩
      exact ⟨⟨x,a⟩,m,rfl⟩
  exact IsEmbedding.subtypeVal.isSimplyConnected_image.mp (by rw [eq]; exact s)

end Brunnian
