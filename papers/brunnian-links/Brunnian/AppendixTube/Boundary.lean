module

public import Brunnian.AppendixTube.Basic

/-!
# Exterior faces and radial cylinders

The ambient frontier of the compact exterior is exactly the disjoint
union of its parametrized faces. Each radial cylinder is an embedded
copy of the product with an interval. Only its outer end meets the
exterior, and only its inner end meets the link.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube.Tubes
open Set Function Topology Appendix unitInterval

variable {n m : ℕ} {L : Link n m} (T : Tubes L)

def side (i : Fin m) : Set (S (n+2)) := range (Subtype.val ∘ T.face i)

def ray (i : Fin m) (z : Circle) := range (T.radial i z)

theorem solid_sub (i : Fin m) : T.solid i ⊆ range (T.map i) := image_subset_range _ _

theorem disjoint_solid : Pairwise (fun i j => Disjoint (T.solid i) (T.solid j)) :=
  fun i j h => (T.disjoint h).mono (T.solid_sub i) (T.solid_sub j)

theorem tube_closure (i : Fin m) : closure (T.tube i) = T.solid i := by
  apply Subset.antisymm (closure_minimal
    (image_mono (prod_mono Subset.rfl Metric.ball_subset_closedBall)) (T.compact_solid i).isClosed)
  have e : closure (univ ×ˢ Metric.ball (0:ℂ) 1 : Set (S n × ℂ)) =
      univ ×ˢ Metric.closedBall (0:ℂ) 1 := by
    rw [closure_prod_eq,closure_univ,closure_ball _ one_ne_zero]
  rw [← e]
  exact image_closure_subset_closure_image (T.op i).continuous

theorem face_emb (i : Fin m) : IsClosedEmbedding (T.face i) := by
  refine (T.face i).continuous.isClosedEmbedding ?_
  intro p q e
  have h := (T.op i).injective (congrArg (fun x : T.X => x.val) e)
  exact Prod.ext (congrArg (fun a : S n × ℂ => a.1) h)
    (Subtype.ext (congrArg (fun a : S n × ℂ => a.2) h))

theorem side_eq (i : Fin m) : T.side i = T.solid i ∩ T.exterior := by
  ext x
  constructor
  · rintro ⟨⟨u,z⟩,rfl⟩
    exact ⟨(T.in_solid i _).mpr (Circle.norm_coe z).le,(T.face i (u,z)).property⟩
  · rintro ⟨⟨p,hp,rfl⟩,h⟩
    have e : ‖p.2‖ = 1 := le_antisymm ((T.in_solid i p).mp ⟨p,hp,rfl⟩)
      ((T.in_exterior i p).mp h)
    exact ⟨(p.1,⟨p.2,mem_sphere_zero_iff_norm.mpr e⟩),rfl⟩

theorem disjoint_side : Pairwise (fun i j => Disjoint (T.side i) (T.side j)) := by
  intro i j h
  rw [T.side_eq,T.side_eq]
  exact (T.disjoint_solid h).mono inter_subset_left inter_subset_left

theorem frontier_exterior : frontier T.exterior = ⋃ i, T.side i := by
  rw [exterior,frontier_compl,frontier,closure_iUnion_of_finite,
    (isOpen_iUnion T.open_tube).interior_eq]
  simp only [T.tube_closure,T.side_eq,← iUnion_inter]
  rfl

theorem interior_exterior : interior T.exterior = (⋃ i, T.solid i)ᶜ := by
  simp only [exterior,interior_compl,closure_iUnion_of_finite,T.tube_closure]

theorem radius (z : Circle) (t : I) : ‖t.val • z.val‖ = t.val := by
  rw [norm_smul,Real.norm_of_nonneg t.property.1,Circle.norm_coe,mul_one]

theorem radial_emb (i : Fin m) (z : Circle) : IsClosedEmbedding (T.radial i z) := by
  refine (T.radial i z).continuous.isClosedEmbedding ?_
  intro p q e
  have h := (T.op i).injective e
  refine Prod.ext (congrArg (fun a : S n × ℂ => a.1) h) (Subtype.ext ?_)
  exact (radius z p.2).symm.trans ((congrArg (fun a : S n × ℂ => ‖a.2‖) h).trans
    (radius z q.2))

theorem radial_support (i : Fin m) (z : Circle) (p : S n × I) :
    T.radial i z p ∈ L.support ↔ p.2 = 0 := by
  change T.map i (p.1,p.2.val • z.val) ∈ L.support ↔ _
  rw [T.support,← norm_eq_zero,radius]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

theorem radial_exterior (i : Fin m) (z : Circle) (p : S n × I) :
    T.radial i z p ∈ T.exterior ↔ p.2 = 1 := by
  change T.map i (p.1,p.2.val • z.val) ∈ T.exterior ↔ _
  rw [T.in_exterior,radius]
  exact ⟨fun h => Subtype.ext (le_antisymm p.2.property.2 h),
    fun h => by rw [h];exact le_rfl⟩

theorem ray_sub (i : Fin m) (z : Circle) : T.ray i z ⊆ T.solid i := by
  rintro _ ⟨p,rfl⟩
  exact (T.in_solid i _).mpr ((radius z p.2).le.trans p.2.property.2)

theorem disjoint_ray (z : Fin m → Circle) :
    Pairwise (fun i j => Disjoint (T.ray i (z i)) (T.ray j (z j))) :=
  fun i j h => (T.disjoint_solid h).mono (T.ray_sub i _) (T.ray_sub j _)

theorem ray_exterior (i : Fin m) (z : Circle) :
    T.ray i z ∩ T.exterior = range (fun u => (T.face i (u,z)).val) := by
  ext y
  constructor
  · rintro ⟨⟨⟨u,t⟩,rfl⟩,a⟩
    have e : t = 1 := (T.radial_exterior i z (u,t)).mp a
    subst t
    exact ⟨u,(T.radial_one i z u).symm⟩
  · rintro ⟨u,rfl⟩
    exact ⟨⟨(u,1),T.radial_one i z u⟩,(T.face i _).property⟩

theorem ray_support (i : Fin m) (z : Circle) :
    T.ray i z ∩ L.support = L.component i := by
  ext y
  constructor
  · rintro ⟨⟨⟨u,t⟩,rfl⟩,a⟩
    have e : t = 0 := (T.radial_support i z (u,t)).mp a
    subst t
    exact ⟨u,(T.radial_zero i z u).symm⟩
  · rintro ⟨u,rfl⟩
    exact ⟨⟨(u,0),T.radial_zero i z u⟩,mem_iUnion.mpr ⟨i,u,rfl⟩⟩

end Brunnian.AppendixTube.Tubes
