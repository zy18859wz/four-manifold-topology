import EmbeddedSurfaces.Geometry.SeedNormalSection
import EmbeddedSurfaces.Algebra.IndexedDiskAlexander

/-! Abelianization of the actual roof-based preliminary complement, from
the signed abelianizations of its long-knot factors, and the derived-valued
genuine normal section. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen Monoid
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Seed.SurfaceFactor
open Rim RimIncidence DiskHistory SectionTracks LongitudeSubgroups BasedDiskGroup Alexander
open Group.Abelianization
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (a : Fin g → LongArc) (s : ∀ i, Cutoff (a i))
  (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
local notation "E" => Loops (DiskWhiskers.Exterior p L a) (DiskWhiskers.base p L a s)
local notation "J" => fun i : Fin g => DiskWhiskers.knotMap p L a s i 1 (s i).d
local notation "pos" => Multiplicative.ofAdd (1:ℤ)
local notation "edges" => DiskAssembly.edgeMap a s
variable (ab : ∀ i : Fin g, Group.Abelianization (Loops (Cutoff.SliceExterior (a i)) (FramedTube.endCircle (s i) 1)) ≃* Zc)
  (local_pos : ∀ i, ab i (of (meridian (FramedTube.endCircle (s i)) 1)) = pos)

include o v local_pos in
/-- The positive abelianization isomorphism for the geometric preliminary
exterior. It sends *every* marked roof meridian to +1, and its composite
with each based geometric knot inclusion is the prescribed local
abelianization, simultaneously. -/
theorem geometric_abelianization (hg : 0 < g) :
    ∃ A : Group.Abelianization E ≃* Zc, (∀ i, A (of (signedMeridian p L a s i)) = pos) ∧
      ∀ i x, A (of (J i x)) = ab i (of x) := by
  let b i := (toCenter (s i)).symm.abelianizationCongr.trans (ab i)
  have bp (i : Fin g) : b i (of (meridian (s i).normalCircle 1)) = pos := by
    change ab i (of ((toCenter (s i)).symm _)) = pos
    rw [← toCenter_meridian (s i),MulEquiv.symm_apply_apply,local_pos]
  let m (i : Fin g) : Marking (DiskAssembly.knotGroup a s i) :=
    ⟨(b i).toMonoidHom.comp of,meridian (s i).normalCircle 1,bp i⟩
  have gen (i : Fin g) := PositiveAbelianization.of_equiv (m i) (b i) (bp i)
  let M := IndexedDiskAlexander.fullMark m
  let U := PositiveAbelianization.equiv (IndexedDiskAlexander.full_generated m gen)
  obtain ⟨e,hm,hj⟩ := simultaneous_exit p L a s o v hg
  refine ⟨e.abelianizationCongr.trans U,fun i => ?_,fun i x => ?_⟩
  · change M.character (e (signedMeridian p L a s i)) = pos
    exact (congrArg M.character (hm i)).trans M.positive
  · change M.character (e (J i x)) = ab i (of x)
    apply (congrArg M.character (hj i 1 x)).trans
    have ha : M.character (PushoutI.of (φ:=edges) i (toCenter (s i) x)) =
        (m i).character (toCenter (s i) x) := PushoutI.lift_of (hf:=fun j => MonoidHom.ext (character_powers (m j))) ..
    exact ha.trans (congrArg ((ab i).toMonoidHom.comp of) ((toCenter (s i)).symm_apply_apply x))

include o v local_pos in
/-- Normalization at *any one* of the signed disk meridians determines a
unique homomorphism to the integers. Its kernel is exactly the commutator
subgroup of the actual exterior group. -/
theorem unique_primitive (c : E →* Zc) (i₀ : Fin g) (hc : c (signedMeridian p L a s i₀) = pos) :
    c.ker = commutator E ∧ (∀ i x, c (J i x) = ab i (of x)) ∧
      ∀ (b : E →* Zc) i, b (signedMeridian p L a s i) = pos → b = c := by
  obtain ⟨A,hm,hj⟩ := geometric_abelianization p L a s o v ab local_pos (Nat.zero_lt_of_lt i₀.isLt)
  let χ := A.toMonoidHom.comp of
  have unique (b : E →* Zc) (i : Fin g) (h : b (signedMeridian p L a s i) = pos) : b = χ := by
    let m : Marking E := ⟨χ,signedMeridian p L a s i,hm i⟩
    exact PositiveAbelianization.unique_character (PositiveAbelianization.of_equiv m A (hm i)) b h
  let m : Marking E := ⟨c,signedMeridian p L a s i₀,hc⟩
  have e := unique c i₀ hc
  refine ⟨PositiveAbelianization.ker_character (PositiveAbelianization.of_equiv m A (hm i₀)),?_,
    fun b i hb => (unique b i hb).trans e.symm⟩
  exact fun i x => (DFunLike.congr_fun e _).trans (hj i x)

include o v local_pos in
/-- The complete section is a genuine product-tube section and maps the
whole surface group into the derived subgroup, with one specified basing
and the actual normalized based longitude substitution. -/
theorem derived_normal (T : ∀ i, FramedTube (s i)) (q : DiskAccess.outside p L (widths a s))
    (i₀ : Fin g) :
    let χ := fun i => (ab i).toMonoidHom.comp of
    let T₀ := normalized a s T χ
    ∃ D : ProductTube (preliminary p L a),
      let h := D.unitSection (ContinuousMap.const _ 1)
      ∃ b : Arrow (DiskWhiskers.base p L a s) (h q.val),
        mapBasedLoops h b = DiskPush.based p L a s T₀ q ∧
        (mapBasedLoops h b).range ≤ commutator E := by
  obtain ⟨A,hm,hj⟩ := geometric_abelianization p L a s o v ab local_pos (Nat.zero_lt_of_lt i₀.isLt)
  let c := A.toMonoidHom.comp of
  let χ := fun i => (ab i).toMonoidHom.comp of
  let T₀ := normalized a s T χ
  have hχ : c.comp (DiskPush.based p L a s T₀ q) = 1 :=
    calibrated p L a s T q χ local_pos c hj
  have hker := (unique_primitive p L a s o v ab local_pos c i₀ (hm i₀)).1
  let D := NormalGerm.productTube p L a s T
  obtain ⟨u,b,he⟩ := based_normal p L a s T₀ q D
  refine ⟨D.reframe u,b,he,?_⟩
  rw [he,← hker]
  rintro _ ⟨x,rfl⟩
  exact DFunLike.congr_fun hχ x

end EmbeddedSurfaces.Geometry.Seed.SurfaceFactor
#print axioms EmbeddedSurfaces.Geometry.Seed.SurfaceFactor.geometric_abelianization
#print axioms EmbeddedSurfaces.Geometry.Seed.SurfaceFactor.unique_primitive
#print axioms EmbeddedSurfaces.Geometry.Seed.SurfaceFactor.derived_normal
