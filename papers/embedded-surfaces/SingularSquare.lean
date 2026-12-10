/-
Coordinate lemmas adapted from the Tau Ceti contributors, copyright (c) 2026.
Released under the Apache 2.0 license.
-/
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import EmbeddedSurfaces.Geometry.SeedFaceGluing

/-! Squares as actual integral singular 2-chains. The simplex and face
coordinate formulas below adapt the Apache-2.0 licensed Tau Ceti module
TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic, at the pin of this
integration. The square-boundary formula keeps all four boundary paths. -/
noncomputable section
open CategoryTheory Convexity Simplicial unitInterval TauCeti.TopCat TauCeti
namespace EmbeddedSurfaces.Geometry.SingularSquare
local notation "toI" => (StdSimplex.homeomorphI : C(StdSimplex ℝ (Fin 2), I))
variable {X : TopCat.{0}}
/-- The inclusion of the `i`-th facet of the standard `2`-simplex. -/
private def facet (i : Fin 3) : C(StdSimplex ℝ (Fin 2), StdSimplex ℝ (Fin 3)) :=
  ⟨StdSimplex.map i.succAbove, StdSimplex.continuous_map ℝ _⟩

section FaceWeights

variable (a : StdSimplex ℝ (Fin 2))

@[simp] private lemma face_zero_weights_zero : (facet 0 a).weights 0 = 0 :=
  StdSimplex.weights_map_succAbove_self 0 a
@[simp] private lemma face_zero_weights_one : (facet 0 a).weights 1 = a.weights 0 :=
  StdSimplex.weights_map_apply_of_injective (f := Fin.succAbove (0 : Fin 3))
    Fin.succAbove_right_injective a 0
@[simp] private lemma face_zero_weights_two : (facet 0 a).weights 2 = a.weights 1 :=
  StdSimplex.weights_map_apply_of_injective (f := Fin.succAbove (0 : Fin 3))
    Fin.succAbove_right_injective a 1
@[simp] private lemma face_one_weights_zero : (facet 1 a).weights 0 = a.weights 0 :=
  StdSimplex.weights_map_apply_of_injective (f := Fin.succAbove (1 : Fin 3))
    Fin.succAbove_right_injective a 0
@[simp] private lemma face_one_weights_one : (facet 1 a).weights 1 = 0 :=
  StdSimplex.weights_map_succAbove_self 1 a
@[simp] private lemma face_one_weights_two : (facet 1 a).weights 2 = a.weights 1 :=
  StdSimplex.weights_map_apply_of_injective (f := Fin.succAbove (1 : Fin 3))
    Fin.succAbove_right_injective a 1
@[simp] private lemma face_two_weights_zero : (facet 2 a).weights 0 = a.weights 0 :=
  StdSimplex.weights_map_apply_of_injective (f := Fin.succAbove (2 : Fin 3))
    Fin.succAbove_right_injective a 0
@[simp] private lemma face_two_weights_one : (facet 2 a).weights 1 = a.weights 1 :=
  StdSimplex.weights_map_apply_of_injective (f := Fin.succAbove (2 : Fin 3))
    Fin.succAbove_right_injective a 1
@[simp] private lemma face_two_weights_two : (facet 2 a).weights 2 = 0 :=
  StdSimplex.weights_map_succAbove_self 2 a

end FaceWeights

/-- The chain of a singular `2`-simplex given as a continuous map from the standard simplex. -/
private abbrev chain₂ (f : C(StdSimplex ℝ (Fin 3), X)) : ((singularChains ℤ).obj X).X 2 :=
  simplexChain ((X.toSSetObjEquiv (.op ⦋2⦌)).symm f) 1

private lemma δ_toSSetObjEquiv_symm (f : C(StdSimplex ℝ (Fin 3), X)) (i : Fin 3)
    (g : C(I, X)) (h : f.comp (facet i) = g.comp toI) :
    (TopCat.toSSet.obj X).δ i ((X.toSSetObjEquiv (.op ⦋2⦌)).symm f) = simplex₁ g := by
  apply (X.toSSetObjEquiv _).injective
  ext w
  rw [TopCat.toSSetObjEquiv_δ_apply, toSSetObjEquiv_simplex₁, Equiv.apply_symm_apply]
  exact congr($h w)

private lemma d_chain₂ (f : C(StdSimplex ℝ (Fin 3), X)) (g₀ g₁ g₂ : C(I, X))
    (h₀ : f.comp (facet 0) = g₀.comp toI)
    (h₁ : f.comp (facet 1) = g₁.comp toI)
    (h₂ : f.comp (facet 2) = g₂.comp toI) :
    ((singularChains ℤ).obj X).d 2 1 (chain₂ f) =
      pathChain ℤ g₀ - pathChain ℤ g₁ + pathChain ℤ g₂ := by
  rw [singularChains_d_simplexChain (n := 1), Fin.sum_univ_three,
    δ_toSSetObjEquiv_symm f 0 g₀ h₀, δ_toSSetObjEquiv_symm f 1 g₁ h₁,
    δ_toSSetObjEquiv_symm f 2 g₂ h₂]
  simp [sub_eq_add_neg]

/-- The weight of the last vertex of the standard `2`-simplex, as a point of the unit
interval. -/
private def lastWeight : C(StdSimplex ℝ (Fin 3), I) :=
  ⟨fun w ↦ ⟨w.weights 2, w.weights_nonneg 2, w.weights_apply_le_one 2⟩,
    (StdSimplex.continuous_weights_apply ℝ 2).subtype_mk _⟩

/-- The sum of the weights of the last two vertices of the standard `2`-simplex, as a point of
the unit interval. -/
private def lastTwoWeights : C(StdSimplex ℝ (Fin 3), I) :=
  ⟨fun w ↦ ⟨w.weights 1 + w.weights 2,
    add_nonneg (w.weights_nonneg 1) (w.weights_nonneg 2), w.weights_one_add_weights_two_le_one⟩,
    (by fun_prop :
      Continuous fun w : StdSimplex ℝ (Fin 3) ↦ w.weights 1 + w.weights 2).subtype_mk _⟩


def horizontal (F : C(I × I,X)) (v : I) : C(I,X) := F.comp ((ContinuousMap.id I).prodMk (.const I v))
def vertical (F : C(I × I,X)) (u : I) : C(I,X) := F.comp ((ContinuousMap.const I u).prodMk (.id I))
private def diagonal (F : C(I × I,X)) : C(I,X) := F.comp ((ContinuousMap.id I).prodMk (.id I))

abbrev chains (X : TopCat.{0}) := (singularChains ℤ).obj X

/-- The lower and upper affine triangles of the square with compatible orientations. -/
def fill (F : C(I × I,X)) : (chains X).X 2 :=
  chain₂ (F.comp (lastTwoWeights.prodMk lastWeight)) - chain₂ (F.comp (lastWeight.prodMk lastTwoWeights))

theorem boundary (F : C(I × I,X)) :
    (chains X).d 2 1 (fill F) =
      pathChain ℤ (horizontal F 0) + pathChain ℤ (vertical F 1)
        - pathChain ℤ (horizontal F 1) - pathChain ℤ (vertical F 0) := by
  have lower := d_chain₂ (F.comp (lastTwoWeights.prodMk lastWeight)) (vertical F 1) (diagonal F) (horizontal F 0)
  have upper := d_chain₂ (F.comp (lastWeight.prodMk lastTwoWeights)) (horizontal F 1) (diagonal F) (vertical F 0)
  have hw (a : StdSimplex ℝ (Fin 2)) : a.weights 0 + a.weights 1 = 1 := a.total_fin_two
  have hlo := lower (by ext a; simp [lastWeight,lastTwoWeights,vertical,StdSimplex.homeomorphI_apply_eq_mk,hw])
    (by ext a; simp [lastWeight,lastTwoWeights,diagonal,StdSimplex.homeomorphI_apply_eq_mk])
    (by ext a; simp [lastWeight,lastTwoWeights,horizontal,StdSimplex.homeomorphI_apply_eq_mk])
  have hhi := upper (by ext a; simp [lastWeight,lastTwoWeights,horizontal,StdSimplex.homeomorphI_apply_eq_mk,hw])
    (by ext a; simp [lastWeight,lastTwoWeights,diagonal,StdSimplex.homeomorphI_apply_eq_mk])
    (by ext a; simp [lastWeight,lastTwoWeights,vertical,StdSimplex.homeomorphI_apply_eq_mk])
  unfold fill
  rw [map_sub,hlo,hhi]
  abel


/-- Two sample points distinguish the two triangles and an interior sheet. -/
def middle : I := ⟨1/2,by norm_num,by norm_num⟩
def middleVertex : StdSimplex ℝ (Fin 3) := StdSimplex.single 1
def diagonalMiddle : StdSimplex ℝ (Fin 3) := facet 1 (StdSimplex.homeomorphI.symm middle)

/-- The linear functional determined by any rule on actual singular 2-simplices. -/
def readTriangles (v : C(StdSimplex ℝ (Fin 3), X) → ℤ) : (chains X).X 2 →ₗ[ℤ] ℤ :=
  chainsDesc (fun s => v (X.toSSetObjEquiv _ s))

def lowerParameter : C(StdSimplex ℝ (Fin 3), I × I) := lastTwoWeights.prodMk lastWeight
def upperParameter : C(StdSimplex ℝ (Fin 3), I × I) := lastWeight.prodMk lastTwoWeights

theorem read_fill (v : C(StdSimplex ℝ (Fin 3), X) → ℤ) (F : C(I × I,X)) :
    readTriangles v (fill F) = v (F.comp lowerParameter)-v (F.comp upperParameter) := by
  simp only [fill,readTriangles,map_sub,chain₂,chainsDesc_simplexChain_one,Equiv.apply_symm_apply]
  rfl

@[simp] theorem lower_vertex : lowerParameter middleVertex = (1,0) := by
  apply Prod.ext <;> apply Subtype.ext <;> norm_num [lowerParameter,middleVertex,lastWeight,lastTwoWeights,Finsupp.single_apply]
@[simp] theorem upper_vertex : upperParameter middleVertex = (0,1) := by
  apply Prod.ext <;> apply Subtype.ext <;> norm_num [upperParameter,middleVertex,lastWeight,lastTwoWeights,Finsupp.single_apply]

private theorem middle_weight : (StdSimplex.homeomorphI.symm middle).weights 1=middle.val := by
  exact congrArg Subtype.val (StdSimplex.homeomorphI.apply_symm_apply middle)

@[simp] theorem lower_middle : lowerParameter diagonalMiddle=(middle,middle) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [lowerParameter,diagonalMiddle,lastWeight,lastTwoWeights,middle_weight]
@[simp] theorem upper_middle : upperParameter diagonalMiddle=(middle,middle) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [upperParameter,diagonalMiddle,lastWeight,lastTwoWeights,middle_weight]


abbrev triangleChain (f : C(StdSimplex ℝ (Fin 3),X)) : (chains X).X 2 := chain₂ f

theorem fill_eq (F : C(I × I,X)) : fill F =
    triangleChain (F.comp lowerParameter)-triangleChain (F.comp upperParameter) := rfl

theorem upper_order (w : StdSimplex ℝ (Fin 3)) : (upperParameter w).1 ≤ (upperParameter w).2 := by
  change w.weights 2 ≤ w.weights 1+w.weights 2
  linarith [w.weights_nonneg 1]

/-- Degree-n chains entirely represented by chains of the punctured space. -/
def away (p : X) (n : ℕ) : Submodule ℤ ((chains X).X n) :=
  LinearMap.range (((singularChains ℤ).map (TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ :
    C({z : X // z≠p},X)))).f n).hom

theorem away_triangle {p : X} (simplex : C(StdSimplex ℝ (Fin 3),X)) (miss : ∀ w, simplex w≠p) :
    triangleChain simplex ∈ away p 2 := by
  let U := TopCat.of {z : X // z≠p}
  let q : U ⟶ X := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  let f : C(StdSimplex ℝ (Fin 3),U) := ⟨fun w => ⟨simplex w,miss w⟩,simplex.continuous.subtype_mk miss⟩
  refine ⟨triangleChain f,?_⟩
  change ((singularChains ℤ).map q).f 2 (simplexChain _ 1) = simplexChain _ 1
  rw [singularChains_map_f_simplexChain]
  apply congrArg (fun s => simplexChain s (1:ℤ))
  apply (X.toSSetObjEquiv _).injective
  ext w
  rfl


/-- Each point below the diagonal has actual barycentric coordinates in the lower triangle. -/
def lowerPoint (u v : I) (h : v≤u) : StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![1-u.val,u.val-v.val,v.val]
  nonneg i := by fin_cases i <;> simp [sub_nonneg.mpr u.property.2,sub_nonneg.mpr (show v.val≤u.val from h),v.property.1]
  total := by rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_three]; simp

theorem lower_coordinates (u v : I) (h : v≤u) : lowerParameter (lowerPoint u v h) = (u,v) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [lowerParameter,lastTwoWeights,lastWeight,lowerPoint]


theorem lower_injective : Function.Injective lowerParameter := by
  intro u v h
  have h₁ := congrArg (fun z : I × I => z.1.val) h
  have h₂ := congrArg (fun z : I × I => z.2.val) h
  change u.weights 1+u.weights 2=v.weights 1+v.weights 2 at h₁
  change u.weights 2=v.weights 2 at h₂
  apply StdSimplex.ext_fin_three <;> linarith [u.total_fin_three,v.total_fin_three]

/-- Chains in a punctured subspace stay there under the singular boundary. -/
theorem boundary_away (p : X) {c : (chains X).X 2} (h : c ∈ away p 2) :
    (chains X).d 2 1 c ∈ away p 1 := by
  let U := TopCat.of {z : X // z≠p}
  let q : U ⟶ X := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨u,hu⟩ := h
  refine ⟨(chains U).d 2 1 u,?_⟩
  change ((singularChains ℤ).map q).f 2 u = c at hu
  rw [←hu]
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (((singularChains ℤ).map q).comm 2 1)) u).symm

/-- Count simplices whose images contain the point. This linear functional
annihilates the image of chains carried by the punctured space. -/
def incidence (p : X) : (chains X).X 2 →ₗ[ℤ] ℤ := by
  classical
  exact readTriangles (fun f => if p ∈ Set.range f then 1 else 0)

theorem incidence_simplex (p : X) (f : C(StdSimplex ℝ (Fin 3),X)) [Decidable (p ∈ Set.range f)] :
    incidence p (triangleChain f) = if p ∈ Set.range f then 1 else 0 := by
  classical
  simp only [incidence,readTriangles,triangleChain,chain₂,chainsDesc_simplexChain_one,Equiv.apply_symm_apply]

theorem incidence_away (p : X) {c : (chains X).X 2} (h : c ∈ away p 2) : incidence p c=0 := by
  classical
  let U := TopCat.of {z : X // z≠p}
  let q : U ⟶ X := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  let j := (((singularChains ℤ).map q).f 2).hom
  have zero : (incidence p).comp j = 0 := by
    apply singularChains_linearMap_ext
    intro s
    change incidence p (((singularChains ℤ).map q).f 2 (simplexChain s 1)) = 0
    rw [singularChains_map_f_simplexChain]
    simp only [incidence,readTriangles,chainsDesc_simplexChain_one,toSSetObjEquiv_toSSet_map_app]
    apply if_neg
    rintro ⟨w,e⟩
    exact (U.toSSetObjEquiv _ s w).property e
  obtain ⟨u,hu⟩ := h
  exact hu ▸ (DFunLike.congr_fun zero u)

end EmbeddedSurfaces.Geometry.SingularSquare
