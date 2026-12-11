import SurfaceConcordance.GlueSixBased

/-! Injectivity of the old double-coset coordinates and their persistence
for the actual protected maps of an iterated ambient connected sum. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u


section
variable {G Γ : Type*} [Group G] [Group Γ] (H : Subgroup G) (L : Subgroup Γ)
    (j : G →* Γ) (inj : Function.Injective j) (eq : L = H.map j)

def labelMap : Label H → Label L :=
  Quotient.map' j (by
    intro a b h
    obtain ⟨x,hx,y,hy,rfl⟩ := DoubleCoset.rel_iff.mp h
    rw [eq]
    exact DoubleCoset.rel_iff.mpr ⟨j x,⟨x,hx,rfl⟩,j y,⟨y,hy,rfl⟩,by simp [mul_assoc]⟩)

include inj in
theorem label_injective : Function.Injective (labelMap H L j eq) := by
  intro d e h
  obtain ⟨x,rfl⟩ := Quotient.exists_rep d
  obtain ⟨y,rfl⟩ := Quotient.exists_rep e
  change label L (j x) = label L (j y) at h
  rw [eq] at h
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,he⟩ := DoubleCoset.eq.mp h
  apply DoubleCoset.eq.mpr
  exact ⟨u,hu,v,hv,inj (by simpa only [map_mul] using he)⟩

def coordinates : Coordinate H ↪ Coordinate L where
  toFun d := ⟨labelMap H L j eq d.val,by
    have inv (D) : reverseLabel L (labelMap H L j eq D) = labelMap H L j eq (reverseLabel H D) := by
      obtain ⟨x,rfl⟩ := Quotient.exists_rep D
      exact congrArg (label L) (map_inv j x).symm
    exact (inv _).trans (congrArg _ d.property.1),by
    have one : labelMap H L j eq (label H 1) = label L 1 := congrArg (label L) (map_one j)
    exact fun h => d.property.2 (label_injective H L j inj eq (h.trans one.symm))⟩
  inj' := fun _ _ h => Subtype.ext (label_injective H L j inj eq (congrArg Subtype.val h))

theorem coordinate_label (d : Coordinate H) (x : G) (h : label H x = d.val) :
    label L (j x) = (coordinates H L j inj eq d).val :=
  congrArg (labelMap H L j eq) h

theorem contained (d : Coordinate H) (y : Γ)
    (hy : label L y = (coordinates H L j inj eq d).val) : y ∈ j.range := by
  obtain ⟨x,hx⟩ := Quotient.exists_rep d.val
  have h : label L (j x) = label L y :=
    (coordinate_label H L j inj eq d x hx).trans hy.symm
  rw [eq] at h
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩ := DoubleCoset.eq.mp h
  exact ⟨u*x*v,by simp only [map_mul]⟩
end

open SmoothInterior
variable {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i,TopologicalSpace (S i)]
    [∀ i,ChartedSpace (Euc 2) (S i)] [∀ i,IsManifold (𝓡 2) ∞ (S i)]
    [∀ i,T2Space (S i)] [∀ i,SecondCountableTopology (S i)] [∀ i,CompactSpace (S i)]
variable {k : ℕ} {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]
    {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim}
    [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
    [∀ i,T2Space (P i)] [∀ i,ConnectedSpace (P i)]
    {HW HZ : Type*} [TopologicalSpace HW] [TopologicalSpace HZ]
    (J : ModelWithCorners ℝ (Euc 4) HW) [ChartedSpace HW W]
    (JZ : ModelWithCorners ℝ (Euc 4) HZ) [ChartedSpace HZ Z]
    [IsManifold J ∞ W] [T2Space W] [ConnectedSpace W] [SecondCountableTopology W]
    [IsManifold JZ ∞ Z] [SecondCountableTopology Z]
    [∀ i,ChartedSpace (Euc 4) (P i)] [∀ i,IsManifold (𝓡 4) ∞ (P i)]
    [∀ i,SecondCountableTopology (P i)] (p : ∀ i,P i)
    (a : ∀ i,C(S i,Z)) (g : ∀ i,C(S i,space J W))
    (seq : Sequence (fun i y => a i y) k P B φ W (fun i y => (g i y).val))
    (smooth : ∀ i,DiskSmooth (𝓡 4) ((B i).e ())) (r : ι) (v : S r)
    [PathConnectedSpace (S r)] [LocallyPathConnectedSpace (S r)]
    (asph : HasContractibleCover Z) (os : OrientedAtlas 2 (S r)) (o : InteriorOrientation J W)
    (eg : InteriorEmbedding J (g r))

local notation "f₀" => (a r)
local notation "f₁" => (ContinuousMap.comp (SmoothInterior.inclusion J W) (g r))
local notation "p₀" => (Path.refl (a r v))
local notation "p₁" => (Path.refl (Subtype.val (g r v)))
local notation "H₀" => (surfaceImage f₀ v p₀)
local notation "H₁" => (surfaceImage f₁ v p₁)

include seq JZ smooth asph os o in
theorem Sequence.corollary_6_3 (C : SubgroupCover (g r v).val H₁)
    {n : ℕ} (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (pi : Function.Injective (surfaceHom f₀ v p₀)) :
    ∃ (K : Subgroup (FundamentalGroup W (g r v).val))
      (M : Decomposition W (g r v).val Z (a r v) P p K)
      (u : Coordinate H₀ ↪ Coordinate H₁),
      surfaceHom f₁ v p₁ = M.fillOld.into.comp (surfaceHom f₀ v p₀) ∧
      (∀ (d : Coordinate H₀) x,label H₀ x = d.val → label H₁ (M.fillOld.into x) = (u d).val) ∧
      (∀ d t,t ∈ indeterminacyInAmbient J (g r v).property C eg → t (u d) = 0) ∧
      ∀ (d : Coordinate H₀) (l : C(S r,space J W)) (el : InteriorEmbedding J l)
        (m : EndMark f₁ ((SmoothInterior.inclusion J W).comp l) v p₁ C)
        (A T : Track (g r) l),m.IsMarked (A.intoAmbient (SmoothInterior.inclusion J W)) →
        m.IsMarked (T.intoAmbient (SmoothInterior.inclusion J W)) →
        ambientMarkedValue J C eg el A (u d) = ambientMarkedValue J C eg el T (u d) := by
  obtain ⟨K,M,_,hom,ig,sub⟩ := seq.based J JZ p smooth r v (a r).continuous
    ((SmoothInterior.inclusion J W).comp (g r)).continuous pi
  have eq : surfaceHom f₁ v p₁ = M.fillOld.into.comp (surfaceHom f₀ v p₀) := hom
  have im : H₁ = (H₀).map M.fillOld.into := by
    unfold surfaceImage
    rw [eq]
    ext y
    exact ⟨by rintro ⟨x,rfl⟩; exact ⟨_,⟨x,rfl⟩,rfl⟩,by
      rintro ⟨_,⟨x,rfl⟩,rfl⟩; exact ⟨x,rfl⟩⟩
  have ji := M.fillOld.into_injective M.inj_old
  let u := coordinates H₀ H₁ M.fillOld.into ji im
  have old (d : Coordinate H₀) (y) (hy : label H₁ y = (u d).val) : y ∈ K :=
    le_of_eq (M.fillOld.into_range.trans M.marked) (contained H₀ H₁ _ ji im d y hy)
  have result (d) := Geometric.corollary_6_3 J JZ asph M os o (g r v).property C eg
    hn genus ig sub (u d) (old d)
  exact ⟨K,M,u,eq,coordinate_label _ _ _ ji im,
    fun d => (result d).1,fun d => (result d).2⟩

end SurfaceConcordance.Sum.Glue.Six
