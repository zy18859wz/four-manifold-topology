import SurfaceConcordance.FamilyValue

/-! Finite subsets of a fixed countable system of actual embedded bands.
All choices of charts and all preferred sheets are made before the pair
of indices is specified. The input contains no moves or obstruction values. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric Manifold CircleCount
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}
    (B : ℕ+ → Patch f)
    (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (L R : Finset ℕ+)
variable [T2Space S] [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (sm : ∀ i, (B i).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X] [CompactSpace S]
variable {M W : Type*} [TopologicalSpace M] [TopologicalSpace W] [T2Space W]
    [ChartedSpace (Euc 3) M] [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 3) ∞ M]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (i : C(X,W)) (hi : Function.Injective i)
    (e : ℕ+ → C(M × ℝ,X)) (b : ℕ+ → Cylinder → M) (O : ℕ+ → Set X)
    (s : S) {w : W} (a : Path w (i (f s)))
    (C : SubgroupCover w (surfaceImage (i.comp f) s a))
    (t : ℕ+ → FundamentalGroup W w)
    (core : ∀ n, IsCore (e n) (b n) i f s a (t n))
    (nontriv : ∀ n, t n ∉ surfaceImage (i.comp f) s a)

include core nontriv in
theorem coherent_family
    (o : OrientedAtlas 3 M) (prod : ∀ n, Product (e n))
    (bands : ∀ n, NeatBand (b n) (trace (e n) f))
    (collar : ∀ n, MiddleCollar (e n) f (b n))
    (op : ∀ n, IsOpen (O n)) (sub : ∀ n, locus (e n) (b n) ⊆ O n)
    (apart : Pairwise fun j k => Disjoint (O j) (O k))
    (distinct : Function.Injective fun n => label (surfaceImage (i.comp f) s a) (t n))
    (U : Set S) (away : ∀ n, Disjoint (f '' U) (O n)) :
    ∃ (B : ℕ+ → Patch f)
      (disj : Pairwise fun j k => Disjoint (range (B j).P) (range (B k).P))
      (sm : ∀ j, (B j).Smooth)
      (D : ℕ+ ↪ Coordinate (surfaceImage (i.comp f) s a)),
      (∀ n, Adapted (B n) (e n) (b n) (O n)) ∧
      (∀ n, (D n).val = label _ (t n)) ∧
      member B ∅ disj sm ef = f ∧
      (∀ L, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (member B L disj sm ef)) ∧
      ∀ L R : Finset ℕ+,
        Generic (track B L R disj sm ef) ∧
        (∀ z, ((track B L R disj sm ef).map z).2 = z.2) ∧
        (∀ r, IsImmersion (𝓡 2) (𝓡 4) ∞
          (fun x => ((track B L R disj sm ef).map (x,r)).1)) ∧
        (∀ x ∈ U, ∀ r, (track B L R disj sm ef).map (x,r) = (f x,r)) ∧
        (∀ k : ConnectedComponents (UnorderedDouble (track B L R disj sm ef).map),
          Nonempty (componentSet k ≃ₜ UnitAddCircle) ∧ IsConnected (orderedOver k)) ∧
        totalCrossings (track B L R disj sm ef) = ((L ∆ R).card : ℕ∞) ∧
        ((track B L R disj sm ef).intoAmbient i).terminalLift C.projection C.covering
          (preferred B disj sm ef i s a C L) (preferred_projects B disj sm ef i s a C L) =
          preferred B disj sm ef i s a C R ∧
        vector B disj L R sm ef i hi s a C = ∑ n ∈ L ∆ R, Finsupp.single (D n) 1 := by
  choose B hB using fun n => (bands n).adapt o (prod n) ((collar n).near ef) ef (op n) (sub n)
  have small (n) : range (B n).P ⊆ O n := by
    rintro _ ⟨x,rfl⟩
    exact (hB n).small x
  have dis : Pairwise fun j k => Disjoint (range (B j).P) (range (B k).P) :=
    fun j k h => (apart h).mono (small j) (small k)
  have avoid (n) : Disjoint U (B n).active := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨y,_,rfl⟩
    exact Set.disjoint_left.mp (away n) ⟨_,hx,rfl⟩ (small n (inP B (mem_range_self y)))
  let r := fun n => (hB n).smooth
  obtain ⟨D,hd,val⟩ := values B dis r ef i hi e b O s a C t core nontriv hB
  have di : Function.Injective D :=
    fun j k h => distinct ((hd j).symm.trans ((congrArg Subtype.val h).trans (hd k)))
  refine ⟨B,dis,r,⟨D,di⟩,hB,hd,member_empty B dis r ef,fun L => member_embedding B dis L r ef,
    fun L R => ⟨generic B dis L R r ef,fun _ => rfl,regular B dis L R r ef,
      fun _ hx => fixed B dis L R r ef U avoid hx,all_cross B dis L R r ef,count B dis L R r ef,
      ?_,val L R⟩⟩
  exact terminal B dis L R r ef i C.projection C.covering (C.preferred (i.comp f) s a)
    (C.preferred_spec (i.comp f) s a).2.1

end SurfaceConcordance.Band.Family
