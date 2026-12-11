import SurfaceConcordance.ImageAppend

/-! Continuous competitors, with no smoothness or local flatness required.
Both projections and the height on the appended embedded cylinder are explicit. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology CircleCount Geometric SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped symmDiff
universe u
namespace Geometric
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z]
    {HW HZ : Type*} [TopologicalSpace HW] [TopologicalSpace HZ]
    (J : ModelWithCorners ℝ (Euc 4) HW) (JZ : ModelWithCorners ℝ (Euc 4) HZ)
    [ChartedSpace HW W] [IsManifold J ∞ W] [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
    [ChartedSpace HZ Z] [IsManifold JZ ∞ Z] [T2Space Z] [SecondCountableTopology Z] [ConnectedSpace Z]
    {w : W} {z : Z} {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    [∀ i, T2Space (P i)] {p : ∀ i, P i} {Old : Subgroup (FundamentalGroup W w)}
    (asph : HasContractibleCover Z) (M : Sum.Decomposition W w Z z P p Old)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (os : OrientedAtlas 2 S) (o : InteriorOrientation J W)
    {f : C(S,space J W)} {v : S} (hw : w ∈ J.interior W) {b : Path w (f v).val}
    (C : SubgroupCover w (surfaceImage ((inclusion J W).comp f) v b))
    (ef : InteriorEmbedding J f)

variable {g : C(S,space J W)} (eg : InteriorEmbedding J g)
    (m : EndMark ((inclusion J W).comp f) ((inclusion J W).comp g) v b C)
    {n : ℕ} (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (pi : Function.Injective (surfaceHom ((inclusion J W).comp f) v b))
    (inside : surfaceImage ((inclusion J W).comp f) v b ≤ Old)
    (D : ℕ+ ↪ Coordinate (surfaceImage ((inclusion J W).comp f) v b))
    (old : ∀ i a, label (surfaceImage ((inclusion J W).comp f) v b) a = (D i).val → a ∈ Old)
    (L R : Finset ℕ+) (T : Track f g)
    (mark : m.IsMarked (T.intoAmbient (inclusion J W)))
    (value : ambientMarkedValue J C ef eg T =
      ∑ i ∈ L ∆ R, Finsupp.single (D i) 1)

include JZ asph M os o hw hn genus pi inside old mark value in
theorem no_real_separation (diff : L ≠ R)
    (φ : S ≃ₜ S) (A : Track f (g.comp (homeoMap φ))) (B : Track (g.comp (homeoMap φ)) g)
    (emb : Function.Injective B.map)
    (hb : m.IsMarked ((Concat.concat A B).intoAmbient (inclusion J W)))
    (u : C(S × I,ℝ)) (inj : Function.Injective fun z => (A.map z,u z)) : False := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  obtain ⟨r,hr⟩ := append_height A B (eg.isEmbedding.injective.comp φ.injective) emb u inj
  have sub := old_coordinates_present J JZ asph M os o hw C ef eg m hn genus pi inside D old L R T mark value _ hb
  have zero : ambientMarkedValue J C ef eg (Concat.concat A B) = 0 := by
    unfold ambientMarkedValue
    rw [continuousQLiftInAmbient_zero_real _ _ _ _ _ _ _ _ _ _ _ _ r hr,map_zero]
  obtain ⟨i,hi⟩ := Finset.symmDiff_nonempty.mpr diff
  have mem := sub (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
  simp [zero] at mem

include JZ asph M os o hw hn genus pi inside old mark value in
theorem no_image_products (diff : L ≠ R) (φ : S ≃ₜ S)
    (correct : ∀ A : Track f (g.comp (homeoMap φ)), ∃ B : Track (g.comp (homeoMap φ)) g,
      Function.Injective B.map ∧ m.IsMarked ((Concat.concat A B).intoAmbient (inclusion J W))) :
    (∀ A : Track f (g.comp (homeoMap φ)), ¬ Function.Injective A.map) ∧
    (∀ P : Track (zeroSection (E:=ℝ) f) (zeroSection (E:=ℝ) (g.comp (homeoMap φ))),
      ¬ Function.Injective P.map) ∧
    (∀ P : Track (zeroSection (E:=AddCircle (1:ℝ)) f)
        (zeroSection (E:=AddCircle (1:ℝ)) (g.comp (homeoMap φ))), ¬ Function.Injective P.map) := by
  have bad (A : Track f (g.comp (homeoMap φ))) (u : C(S × I,ℝ))
      (inj : Function.Injective fun z => (A.map z,u z)) : False := by
    obtain ⟨B,bi,hb⟩ := correct A
    exact no_real_separation J JZ asph M os o hw C ef eg m hn genus pi inside D old L R T mark value diff φ A B bi hb u inj
  refine ⟨fun A inj => bad A (.const _ 0) (fun _ _ e => inj (congrArg Prod.fst e)),
    fun P inj => bad (forgetExtra P) (extraHeight P) (forgetExtra_injective P inj),?_⟩
  intro P inj
  obtain ⟨h,proj,_,_⟩ := exists_real_height_rel ((extraHeight P).comp .prodSwap) ∅
    (extraHeight_zero P) (by simp)
  apply bad (forgetExtra P) (h.comp .prodSwap)
  intro a c e
  exact forgetExtra_injective P inj (Prod.ext (congrArg (fun q : (space J W × I) × ℝ => q.1) e) ((proj (a.2,a.1)).symm.trans
    ((congrArg (fun r : ℝ => (r : AddCircle (1:ℝ))) (congrArg Prod.snd e)).trans (proj (c.2,c.1)))))

variable {K : Type*} [TopologicalSpace K] [ChartedSpace (Euc 2) K] [IsManifold (𝓡 2) ∞ K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    (d : C(K,space J W)) (ed : InteriorEmbedding J d)
    (liftD : C(K,C.Total)) (projD : (C.projection : C.Total → W) ∘ liftD = (inclusion J W).comp d)
    (uniqueF : (range f ∩ range d).Subsingleton) (uniqueG : (range g ∩ range d).Subsingleton)
    (meetsF : ∃ s t, C.preferred ((inclusion J W).comp f) v b s = liftD t)
    (meetsG : ∃ s t, m.terminal s = liftD t)
    (regular : letI := euclidean J W
               ∀ z : S × K, f z.1 = d z.2 →
                 NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (f ∘ Prod.fst) (d ∘ Prod.snd) z)

include JZ asph M os o hw hn genus pi inside old mark value ed projD uniqueF uniqueG meetsF meetsG regular in
theorem dual_nonconcordance (diff : L ≠ R) (φ : S ≃ₜ S) :
    (∀ A : Track f (g.comp (homeoMap φ)), ¬ Function.Injective A.map) ∧
    (∀ P : Track (zeroSection (E:=ℝ) f) (zeroSection (E:=ℝ) (g.comp (homeoMap φ))),
      ¬ Function.Injective P.map) ∧
    (∀ P : Track (zeroSection (E:=AddCircle (1:ℝ)) f)
        (zeroSection (E:=AddCircle (1:ℝ)) (g.comp (homeoMap φ))), ¬ Function.Injective P.map) := by
  apply no_image_products J JZ asph M os o hw C ef eg m hn genus pi inside D old L R T mark value diff φ
  intro A
  obtain ⟨_,H,_,inj,hb,_,_⟩ := lemma_2_14 J C ef eg m d ed liftD projD uniqueF uniqueG meetsF meetsG regular hn genus pi φ A
  exact ⟨reparametrizeTop g φ H,inj,hb⟩

end Geometric
end SurfaceConcordance
