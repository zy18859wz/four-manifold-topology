import SurfaceConcordance.SinglePerturbation
import SurfaceConcordance.RelativeClass

/-! Spatial short paths and affine interpolation of the actual target clocks
produce a homotopy *through tracks*. No flag of a relative class is assumed. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Set Filter Topology
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f g : C(S,X)}

/-- The two clocks need not agree except where the collars require it. -/
theorem relEnds_of_spatial (A B : Track f g) (h : C(I × (S × I),X))
    (hz : ∀ z, h (0,z) = (A.map z).1) (ho : ∀ z, h (1,z) = (B.map z).1)
    (fix : ∀ r z, A.map z = B.map z → h (r,z) = (A.map z).1) : RelEnds A B := by
  let m (z : I × (S × I)) := (h z,Icc.convexComb (A.map z.2).2 (B.map z.2).2 z.1)
  have cm : Continuous m := by
    refine h.continuous.prodMk (Continuous.subtype_mk ?_ _)
    change Continuous fun z : I × (S × I) =>
      (1 - (z.1 : ℝ)) * ((A.map z.2).2 : ℝ) + (z.1 : ℝ) * ((B.map z.2).2 : ℝ)
    fun_prop
  have eq {z} (e : A.map z = B.map z) (r : I) : m (r,z) = A.map z := by
    simp [m,fix r z e,← e]
  let T (r : I) : Track f g :=
    { map := ⟨fun z => m (r,z), cm.comp (continuous_const.prodMk continuous_id)⟩
      bottom := by
        filter_upwards [A.bottom,B.bottom] with t ha hb x
        exact (eq ((ha x).trans (hb x).symm) r).trans (ha x)
      top := by
        filter_upwards [A.top,B.top] with t ha hb x
        exact (eq ((ha x).trans (hb x).symm) r).trans (ha x)
      interior := by
        intro x t l u
        obtain ⟨a,b⟩ := A.interior x t l u
        obtain ⟨c,d⟩ := B.interior x t l u
        change 0 < Icc.convexComb _ _ r ∧ Icc.convexComb _ _ r < 1
        rcases le_total (A.map (x,t)).2 (B.map (x,t)).2 with e|e
        · exact ⟨a.trans_le (Icc.le_convexComb e r),(Icc.convexComb_le e r).trans_lt d⟩
        · rw [← Icc.convexComb_symm (B.map (x,t)).2 (A.map (x,t)).2 r]
          exact ⟨c.trans_le (Icc.le_convexComb e _),(Icc.convexComb_le e _).trans_lt b⟩ }
  have ext {U V : Track f g} (e : ∀ z, U.map z = V.map z) : U = V := by
    cases U; cases V
    rw [Track.mk.injEq]
    exact ContinuousMap.ext e
  exact ⟨T,cm,ext (by intro z; change m (0,z) = _; simp [m,hz]),
    ext (by intro z; change m (1,z) = _; simp [m,ho])⟩

variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]

theorem exists_generic_in (A : Track f g) (fi : Function.Injective f) (gi : Function.Injective g)
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)
    (W : Set ((S × I) × X × I)) (opW : IsOpen W) (hw : ∀ z, (z,A.map z) ∈ W) :
    ∃ B : Track f g, RelEnds A B ∧ Generic B ∧ ∀ z, (z,B.map z) ∈ W := by
  obtain ⟨U,op,diag,h,hz,ho,fix⟩ := External.short_paths (Euc 4) X
  let P (w : (S × I) × X × I) := ((A.map w.1).1,w.2.1)
  have cp : Continuous P := (A.map.continuous.comp continuous_fst).fst.prodMk continuous_snd.fst
  obtain ⟨B,gen,hb⟩ := perturb_track A fi gi sf sg (W ∩ P ⁻¹' U)
    (opW.inter (op.preimage cp)) (fun z => ⟨hw z,diag _⟩)
  let q : C(S × I,U) := ⟨fun z => ⟨P (z,B.map z),(hb z).2⟩,
    (cp.comp (continuous_id.prodMk B.map.continuous)).subtype_mk _⟩
  exact ⟨B,relEnds_of_spatial A B (h.comp (.prodMap (.id I) q)) (fun z => hz (q z))
    (fun z => ho (q z)) (fun r z e => fix (q z) r (congrArg Prod.fst e)),gen,fun z => (hb z).1⟩

theorem exists_generic (A : Track f g) (fi : Function.Injective f) (gi : Function.Injective g)
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g) :
    ∃ B : Track f g, RelEnds A B ∧ Generic B := by
  obtain ⟨B,h,t,_⟩ := exists_generic_in A fi gi sf sg univ isOpen_univ (fun _ => trivial)
  exact ⟨B,h,t⟩
end SurfaceConcordance.Geometric
