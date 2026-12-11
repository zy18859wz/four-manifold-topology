import SurfaceConcordance.SumHomology

/-! Mayer–Vietoris on the lifted open cover. First split disjoint unions,
then apply the two-set exact sequence to the full (possibly infinite) cover. -/
noncomputable section
namespace SurfaceConcordance.Sum
open Set Topology
universe u
set_option maxHeartbeats 1000000

variable {X : Type u} [TopologicalSpace X]

theorem Partition.zero {V : Set X} {ι : Type u} {B : ι → Type u}
    [∀ i, TopologicalSpace (B i)] {j : ∀ i, C(B i,X)}
    (h : Partition V j) (zero : ∀ i, Subsingleton (H₂ (B i))) :
    Subsingleton (H₂ V) := by
  have e : (LinearMap.id : H₂ V →ₗ[ℤ] H₂ V) = 0 := by
    apply (External.disjoint_homology j h (H₂ V) (fun _ => 0)).unique
    · intro i v
      rw [(zero i).elim v 0,map_zero,map_zero,map_zero]
    · exact fun _ _ => rfl
  exact ⟨fun v z => (LinearMap.congr_fun e v).trans (LinearMap.congr_fun e z).symm⟩

theorem Partition.join {ι : Type} {J : ι → Type u} {B : ι → Type u}
    [∀ i, TopologicalSpace (B i)] {V : ι → Set X} {j : ∀ i, J i → C(B i,X)}
    (h : ∀ i, Partition (V i) (j i)) (disj : Pairwise fun i k => Disjoint (V i) (V k)) :
    Partition (⋃ i, V i) (B:=fun a : Σ i, J i => B a.1) (fun a => j a.1 a.2) := by
  refine ⟨fun a => (h a.1).1 _,?_,?_⟩
  · rintro ⟨i,c⟩ ⟨k,d⟩ ne
    by_cases e : i = k
    · subst k
      exact (h i).2.1 (fun f => ne (congrArg (Sigma.mk i) f))
    · exact (disj e).mono ((h i).into c) ((h k).into d)
  · ext z
    constructor
    · intro hz
      obtain ⟨⟨i,c⟩,hc⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨i,(h i).into c hc⟩
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      rw [← (h i).2.2] at hi
      obtain ⟨c,hc⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨⟨i,c⟩,hc⟩

theorem mv_right {U V : Set X} (zero : Subsingleton (H₂ U)) (iso : Function.Bijective (mv U V)) :
    Function.Bijective (hm (inclusion V)) := by
  have right (a : H₂ V) : mv U V (0,a) = hm (inclusion V) a := by
    change hm (inclusion U) 0 + _ = _
    rw [map_zero,zero_add]; rfl
  constructor
  · intro x y eq
    exact congrArg Prod.snd (iso.1 ((right x).trans (eq.trans (right y).symm)))
  · intro x
    obtain ⟨⟨a,b⟩,rfl⟩ := iso.2 x
    rw [zero.elim a 0]
    exact ⟨b,(right b).symm⟩

theorem Partition.extend {V : Set X} {ι : Type u} {B : ι → Type u}
    [∀ i, TopologicalSpace (B i)] {j : ∀ i, C(B i,X)}
    (h : Partition V j) (iso : Function.Bijective (hm (inclusion V)))
    (M : Type u) [AddCommGroup M] (f : ∀ i, H₂ (B i) →ₗ[ℤ] M) :
    ∃! L : H₂ X →ₗ[ℤ] M, ∀ i v, L (hm (j i) v) = f i v := by
  let e := LinearEquiv.ofBijective (hm (inclusion V)) iso
  have key (i : ι) (v : H₂ (B i)) : e (hm (submap (h.into i)) v) = hm (j i) v :=
    (hm_comp_apply (submap (h.into i)) (inclusion V) v).symm
  obtain ⟨F,hF,uniq⟩ := External.disjoint_homology j h M f
  refine ⟨F ∘ₗ e.symm.toLinearMap,?_,?_⟩
  · intro i v
    rw [← key,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,hF]
  · intro L hL
    have G := uniq (L ∘ₗ e.toLinearMap) (by
      intro i v
      rw [LinearMap.comp_apply,LinearEquiv.coe_coe,key,hL])
    apply LinearMap.ext
    intro x
    rw [← G,LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]

variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z]
    {w : W} {z : Z} {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    {p : ∀ i, P i} {Old : Subgroup (FundamentalGroup W w)}
    (D : Decomposition W w Z z P p Old) (C : SubgroupCover w ⊥)

abbrev Piece.lifted (A : Piece W w) := C.projection ⁻¹' A.U

theorem Decomposition.disjoint_above :
    Pairwise fun i j => Disjoint ((D.side i).lifted C) ((D.side j).lifted C) :=
  fun _ _ h => (D.separate h).preimage _

theorem Decomposition.mv_bijective :
    Function.Bijective (mv (D.old.lifted C) (⋃ i, (D.side i).lifted C)) := by
  let T (i : Fin k) := D.old.U ∩ (D.side i).U
  have eq : (D.old.lifted C) ∩ (⋃ i, (D.side i).lifted C) = C.projection ⁻¹' ⋃ i, T i := by
    rw [inter_iUnion,preimage_iUnion]
    rfl
  have vanish := External.spherical_collar_homology C.projection C.covering T
    (fun i => D.old.op.inter (D.side i).op)
    (fun i j h => (D.separate h).mono inter_subset_right inter_subset_right) D.neck
  apply External.mv_fragment _ _ (D.old.op.preimage C.projection.continuous)
    (isOpen_iUnion fun i => (D.side i).op.preimage C.projection.continuous)
  · rw [← preimage_iUnion, ← preimage_union, D.cover, preimage_univ]
  · rw [eq]; exact vanish.1
  · rw [eq]; exact vanish.2

end SurfaceConcordance.Sum
