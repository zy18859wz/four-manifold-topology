import SurfaceConcordance.SumGeometry

/-! Van Kampen for an open star and removal of marked interior points.
The factors are subgroups of the actual ambient fundamental group. -/
noncomputable section
namespace SurfaceConcordance
open Geometric Set Topology Sum
universe u

/-- The star-shaped open-cover instance of van Kampen. No hypothesis
about the dimensions of the pieces. The base paths into the leaves run
through the central open set. -/
axiom External.vanKampen_star {W : Type u} [TopologicalSpace W] {w : W}
    {k : ℕ} (A : Piece W w) (B : Fin k → Piece W w)
    (cov : A.U ∪ (⋃ i, (B i).U) = univ)
    (disj : Pairwise fun i j => Disjoint (B i).U (B j).U)
    (paths : ∀ i, AccessVia A (B i))
    (neck : ∀ i, SimplyConnectedSpace ↥(A.U ∩ (B i).U))
    (G : Type u) [Group G] (r : FundamentalGroup A.U A.v →* G)
    (s : ∀ i, FundamentalGroup (B i).U (B i).v →* G) :
    ∃! f : FundamentalGroup W w →* G, (∀ a, f (A.hom a) = r a) ∧
      ∀ i a, f ((B i).hom a) = s i a

axiom External.neck_simply_connected (T : Type u) [TopologicalSpace T]
    (h : SphericalNeck T) : SimplyConnectedSpace T

/-- Puncturing at finitely many Euclidean points preserves the first and
second homotopy groups, compatibly with change of basepoint. -/
axiom External.puncture_four {Y X : Type u} [TopologicalSpace Y] [TopologicalSpace X]
    [T2Space X] [PathConnectedSpace Y] (j : C(Y,X)) (op : IsOpenEmbedding j)
    (omitted : (Set.range j)ᶜ.Finite)
    (interior : ∀ y ∉ Set.range j, ∃ T : Set X, IsOpen T ∧ y ∈ T ∧ Nonempty (T ≃ₜ Euc 4))
    (v : Y) {x : X} (b : Path x (j v)) :
    Function.Bijective (surfaceHom j v b) ∧
      ∃ L : PiTwo Y v ≃ₗ[ℤ] PiTwo X x, ∀ a z,
        L (piTwoRep Y v a z) = piTwoRep X x (surfaceHom j v b a) (L z)

/-- Covering-space invariance of higher homotopy groups, contractible case. -/
axiom External.cover_piTwo_zero {X : Type u} [TopologicalSpace X] (x : X)
    (h : HasContractibleCover X) : Subsingleton (PiTwo X x)

namespace Sum
variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z]
    {w : W} {z : Z} {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    {p : ∀ i, P i} {Old : Subgroup (FundamentalGroup W w)}
    (D : Decomposition W w Z z P p Old)

theorem Decomposition.universal (G : Type u) [Group G]
    (r : FundamentalGroup D.old.U D.old.v →* G)
    (s : ∀ i, FundamentalGroup (D.side i).U (D.side i).v →* G) :
    ∃! f : FundamentalGroup W w →* G, (∀ a, f (D.old.hom a) = r a) ∧
      ∀ i a, f ((D.side i).hom a) = s i a :=
  External.vanKampen_star _ _ D.cover D.separate D.paths
    (fun i => External.neck_simply_connected _ (D.neck i)) G r s

theorem Decomposition.retraction :
    ∃ r : FundamentalGroup W w →* FundamentalGroup D.old.U D.old.v,
      (∀ a, r (D.old.hom a) = a) ∧ ∀ i b, r ((D.side i).hom b) = 1 :=
  (D.universal _ (MonoidHom.id _) (fun _ => 1)).exists

theorem Decomposition.inj_old : Function.Injective D.old.hom := by
  obtain ⟨r,left,_⟩ := D.retraction
  exact Function.LeftInverse.injective (g:=r) left

theorem Decomposition.inj_side (i : Fin k) : Function.Injective (D.side i).hom := by
  let G (j : Fin k) := FundamentalGroup (D.side j).U (D.side j).v
  let s : ∀ j, G j →* G i := Pi.mulSingle i (MonoidHom.id (G i))
  obtain ⟨f,_,h⟩ := (D.universal (G i) 1 s).exists
  apply Function.LeftInverse.injective (g:=f)
  intro a
  rw [h]
  simp [s]
  rfl

theorem Decomposition.separated (i : Fin k) :
    FreeFactorAction.Separated Old (D.side i).K := by
  obtain ⟨r,left,kill⟩ := D.retraction
  rintro u t ht hconj
  rw [← D.marked] at ht
  obtain ⟨a,rfl⟩ := ht
  obtain ⟨b,hb⟩ := hconj
  have e := congrArg r hb
  rw [kill,map_mul,map_mul,map_inv,left] at e
  have ha : a = 1 := by
    calc
      _ = r u * ((r u)⁻¹ * a * r u) * (r u)⁻¹ := by group
      _ = 1 := by rw [← e]; group
  rw [ha,map_one]

variable {X : Type u} [TopologicalSpace X] [T2Space X] {x : X}
  {A : Piece W w} {n : ℕ} (T : Fill A X x n) (inj : Function.Injective A.hom)

def Fill.isoGroup (inj : Function.Injective A.hom) : A.K ≃* FundamentalGroup X x :=
  (MonoidHom.ofInjective inj).symm.trans (MulEquiv.ofBijective (surfaceHom T.j A.v T.access)
    (External.puncture_four T.j T.emb T.omitted T.interior A.v T.access).1)

theorem Fill.equivariant :
    ∃ L : PiTwo X x ≃ₗ[ℤ] PiTwo A.U A.v, ∀ (a : A.K) b,
    L (piTwoRep X x (T.isoGroup inj a) b) =
      piTwoRep A.U A.v ((MonoidHom.ofInjective inj).symm a) (L b) := by
  obtain ⟨L,h⟩ := (External.puncture_four T.j T.emb T.omitted T.interior A.v T.access).2
  refine ⟨L.symm,fun a b => L.injective ?_⟩
  rw [LinearEquiv.apply_symm_apply,h,LinearEquiv.apply_symm_apply]
  rfl

include D in
theorem Decomposition.old_iso [T2Space Z] :
    Nonempty (Old ≃* FundamentalGroup Z z) :=
  D.marked ▸ Nonempty.intro (D.fillOld.isoGroup D.inj_old)

end Sum
end SurfaceConcordance
