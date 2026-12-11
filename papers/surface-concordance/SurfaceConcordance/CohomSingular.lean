import SurfaceConcordance.CohomTriangles
import SurfaceConcordance.CohomHolonomy

/-! Degree-one singular cohomology with local coefficients, in
coordinates at the last vertex of each singular simplex. -/
noncomputable section
namespace SurfaceConcordance.LocalOne
open Topology
variable {S M : Type*} [TopologicalSpace S] [AddCommGroup M] {v x y z : S}
    (b : ∀ x : S, Path v x) (ρ : Representation ℤ (FundamentalGroup S v) M)

/-- There is one value on every singular 1-simplex, in its last fiber.
The cocycle test ranges over all real singular triangles. -/
def SingularCocycle (c : ∀ x y : S, Path x y → M) : Prop :=
  ∀ ⦃x y z : S⦄ (p : Path x y) (q : Path y z) (r : Path x z), TriangleFills p q r →
    c x z r = c y z q + ρ (hol b q) (c x y p)

/-- Principal cochains have the sign convention transport of the
initial value minus the terminal value. -/
def SingularVanishing : Prop :=
  ∀ c : ∀ x y : S, Path x y → M, SingularCocycle b ρ c →
    ∃ m : S → M, ∀ ⦃x y : S⦄ (p : Path x y), c x y p = ρ (hol b p) (m x) - m y

theorem principal (m : S → M) : SingularCocycle b ρ
    (fun x y p => ρ (hol b p) (m x) - m y) := by
  intro x y z p q r h
  dsimp only
  rw [← hol_congr b (filling_relation h),hol_trans,map_mul,Module.End.mul_apply,map_sub]
  abel

variable {b ρ} {c : ∀ x y : S, Path x y → M} (hc : SingularCocycle b ρ c)
include hc
namespace SingularCocycle

theorem trans (p : Path x y) (q : Path y z) :
    c x z (p.trans q) = c y z q + ρ (hol b q) (c x y p) := hc _ _ _ (triangle_trans p q)

theorem refl (x : S) : c x x (Path.refl x) = 0 := by
  have h := hc.trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl,hol_refl,map_one] at h
  exact (add_left_cancel (show c x x (Path.refl x) + c x x (Path.refl x) =
    c x x (Path.refl x) + 0 from h.symm.trans (add_zero _).symm))

theorem homotopic {p q : Path x y} (h : p.Homotopic q) : c x y p = c x y q := by
  obtain ⟨H⟩ := h
  let r : Path x y := ⟨⟨fun s => H (s,s),H.continuous.comp (continuous_id.prodMk continuous_id)⟩,
    H.source 0,H.target 1⟩
  have e := hc (Path.refl x) q r (triangle_square _ _ _ H.toContinuousMap
    H.source (fun s => H.apply_one s) (fun _ => rfl))
  have f := hc p (Path.refl y) r (triangle_square _ _ _ (H.toContinuousMap.comp .prodSwap)
    (fun s => H.apply_zero s) H.target (fun _ => rfl))
  rw [hc.refl,map_zero,add_zero] at e
  rw [hc.refl,zero_add,hol_refl,map_one] at f
  exact f.symm.trans e

def loops (g : FundamentalGroup S v) : M :=
  g.toPath.lift (c v v) (fun _ _ h => hc.homotopic h)

theorem on_loop (p : Path v v) :
    hc.loops (FundamentalGroup.fromPath ⟦p⟧) = c v v p := rfl

variable (hb : b v = Path.refl v)
include hb

theorem crossed (g h : FundamentalGroup S v) :
    hc.loops (g*h) = hc.loops g + ρ g (hc.loops h) := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  obtain ⟨q,hq⟩ := Path.Homotopic.Quotient.mk_surjective h.toPath
  rw [← show FundamentalGroup.fromPath ⟦p⟧ = g from congrArg FundamentalGroup.fromPath hp,
      ← show FundamentalGroup.fromPath ⟦q⟧ = h from congrArg FundamentalGroup.fromPath hq]
  change c v v (q.trans p) = c v v p + ρ _ (c v v q)
  rw [hc.trans,hol_loop b hb]
  rfl

theorem descend (h : H1Vanishing ρ) :
    ∃ m : S → M, ∀ ⦃x y : S⦄ (p : Path x y), c x y p = ρ (hol b p) (m x) - m y := by
  obtain ⟨u,hu⟩ := h hc.loops (hc.crossed hb)
  refine ⟨fun x => u - c v x (b x),?_⟩
  intro x y p
  have he := hc.homotopic (undo b p)
  have hp : c v v (based b p) = ρ (hol b p) u - u := hu (hol b p)
  rw [hc.trans,hc.trans,hol_mark b hb,map_one,hp] at he
  change c v y (b y) + (ρ (hol b p) u - u) = c x y p + ρ (hol b p) (c v x (b x)) at he
  change c x y p = ρ (hol b p) (u - c v x (b x)) - (u - c v y (b y))
  rw [map_sub,sub_sub_eq_add_sub]
  exact (eq_sub_of_add_eq he.symm).trans (by abel)

end SingularCocycle
end SurfaceConcordance.LocalOne
