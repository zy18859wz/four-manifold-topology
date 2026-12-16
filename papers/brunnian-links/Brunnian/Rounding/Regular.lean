module

public import Brunnian.Rounding.Polar
public import Brunnian.Partner.Complement
public import Brunnian.Branched.Germs

/-!
# Local regularity with a prescribed edge

The edge is the intrinsic boundary, defined by failure to have a chart
in the full plane. Regularity of the marked pair is invariant both under
local diffeomorphisms and under agreement on a neighborhood.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function Filter Topology Branched Partner KnotUnits Stereo
open scoped ContDiff

variable {A B E G N U W : Region} {x : V} {f : V → V}

def Regular (A E : Region) (x : V) : Prop :=
  ModeledAt A (half 3) x ∧ (x ∈ edge 3 A ↔ x ∈ E)

theorem charts (h : NearDiff f A B x) (P : Region) :
    ModeledAt A P x ↔ ModeledAt B P (f x) := by
  obtain ⟨U,W,hu,hw,hx,d⟩ := h
  have m := d.modeledAt_iff (P := P) hx
  exact ⟨fun a => (m.mp (a.localize hu hx.2 (by rw [inter_assoc,inter_self]))).localize
    hw (d.maps hx).2 (by rw [inter_assoc,inter_self]),
    fun b => (m.mpr (b.localize hw (d.maps hx).2 (by rw [inter_assoc,inter_self]))).localize
      hu hx.2 (by rw [inter_assoc,inter_self])⟩

theorem regular_iff (h : NearDiff f A B x) (e : x ∈ E ↔ f x ∈ G) :
    Regular A E x ↔ Regular B G (f x) := by
  have hx := h.mem
  simp only [Regular,edge,inside,mem_ofPred_eq,Set.mem_sdiff,hx.1,hx.2,true_and,
    charts h (half 3),charts h (plane 3),e]

theorem Regular.local (r : Regular A E x) (hx : x ∈ A)
    (a : ∀ᶠ z in 𝓝 x, z ∈ B ↔ z ∈ A) (e : x ∈ G ↔ x ∈ E) : Regular B G x := by
  have h : NearDiff id B A x := (NearDiff.of_diff (IsDiff.id _) hx).change a
    (Eventually.of_forall fun _ => Iff.rfl)
  exact (regular_iff h e).mpr r

theorem Regular.image (r : Regular A E x) (hx : x ∈ A) (s : E ⊆ A)
    (h : IsEmb f A N) : Regular (f '' A) (f '' E) (f x) := by
  refine (regular_iff (NearDiff.of_diff h.onto_image hx) ?_).mp r
  exact ⟨fun a => ⟨_,a,rfl⟩,by
    rintro ⟨y,hy,e⟩
    rwa [← h.inj (s hy) hx e]⟩

theorem near_chart (ho : IsOpen U) (hw : IsOpen W)
    (h : IsDiff f (A ∩ U) (B ∩ W)) (hx : x ∈ A ∩ U) : NearDiff f A B x :=
  ⟨U,W,ho,hw,hx,h⟩

theorem half_model (hx : x ∈ half 3) :
    Regular (half 3) {z | z 0 = 0} x := by
  refine ⟨⟨univ,univ,isOpen_univ,isOpen_univ,mem_univ _,.refl _⟩,?_⟩
  change (x ∈ half 3 ∧ x ∉ inside 3 (half 3)) ↔ x 0 = 0
  rw [and_iff_right hx,inside_half_iff (by decide),and_iff_right hx.1,not_lt]
  exact ⟨fun h => le_antisymm h hx.2,fun e => e.le⟩

/-- Switch between third-coordinate and first-coordinate half-spaces. -/
def exchange (z : V) := pt (z 2) (z 1) (z 0) 0 0

theorem exchange_height (z : V) : exchange z 0 = z 2 := rfl

theorem exchange_smooth : ContDiff ℝ ∞ exchange := by
  apply contDiff_pi.mpr
  intro i
  unfold exchange pt
  split_ifs <;> fun_prop

theorem exchange_plane (z : V) : exchange z ∈ plane 3 := by
  intro i hi
  unfold exchange pt
  split_ifs <;> first | rfl | omega

theorem exchange_diff : IsDiff exchange (plane 3) (plane 3) := by
  have i : LeftInvOn exchange exchange (plane 3) := fun _ h => unpack3 h
  exact ⟨⟨fun _ _ => exchange_plane _,.of_contDiff exchange_smooth,exchange,i,
    .of_contDiff exchange_smooth⟩,fun z hz => ⟨_,exchange_plane z,i hz⟩⟩

theorem chart_regular (h : NearDiff f (plane 3) (plane 3) x)
    (a : A ⊆ plane 3) (hx : x ∈ A)
    (m : ∀ᶠ z in 𝓝[plane 3] x, z ∈ A ↔ 0 ≤ f z 2)
    (e : x ∈ E ↔ f x 2 = 0) : Regular A E x := by
  have p := (NearDiff.of_diff exchange_diff h.mem.2).comp h
  have q : NearDiff (exchange ∘ f) A (half 3) x := by
    refine p.restrict a (fun _ h => h.1) hx ?_
    filter_upwards [m] with z hz
    exact hz.trans (and_iff_right (exchange_plane (f z))).symm
  exact (regular_iff q (G := {z | z 0 = 0}) e).mpr (half_model q.mem.2)

end Brunnian.Bing.Bend
