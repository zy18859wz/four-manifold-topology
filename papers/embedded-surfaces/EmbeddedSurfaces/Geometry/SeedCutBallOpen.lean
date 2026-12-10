import EmbeddedSurfaces.Geometry.SeedCutBallCap
import EmbeddedSurfaces.Geometry.SeedCutBallStretch

/-! Simultaneously open every slit into an ordinary planar top boundary. -/
noncomputable section
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed.CutBall
open Stretch
local notation "B" => (3/2:ℝ)

def near {g : ℕ} (x : ℝ) (i : Fin g) : Prop := |x-center i|<B

theorem near_unique {g : ℕ} {i j : Fin g} {x : ℝ} (a : near x i) (b : near x j) : i=j := by
  obtain ⟨a₁,a₂⟩ := abs_lt.mp a
  obtain ⟨b₁,b₂⟩ := abs_lt.mp b
  rcases lt_trichotomy i j with h|h|h
  · linarith [Cycles.gap h]
  · exact h
  · linarith [Cycles.gap h]

theorem near_bound {g : ℕ} {x : ℝ} {i : Fin g} (n : near x i) : |x|<radius g := by
  obtain ⟨a,b⟩ := abs_lt.mp n
  exact abs_lt.mpr ⟨by linarith [center_pos i,center_margin i],by linarith [center_margin i]⟩

def allShift {g : ℕ} (x y : ℝ) (u : Fin g → Bank) :=
  x + ∑ i, singleShift (center i) x y (u i)

theorem allShift_single {g : ℕ} {x : ℝ} {i : Fin g} (n : near x i) (y : ℝ) (u : Fin g → Bank) :
    allShift x y u = x+singleShift (center i) x y (u i) := by
  unfold allShift; congr 1
  apply Finset.sum_eq_single i
  · intro j _ h
    exact off_support (le_of_not_gt fun a => h (near_unique a n)) .. 
  · simp

theorem allShift_none {g : ℕ} {x : ℝ} (n : ∀ i : Fin g, ¬near x i) (y : ℝ) (u : Fin g → Bank) :
    allShift x y u = x := by
  unfold allShift
  rw [Finset.sum_eq_zero (fun i _ => off_support (le_of_not_gt (n i)) ..),add_zero]

theorem allShift_near {g : ℕ} {x y : ℝ} {u : Fin g → Bank} (hy : y≤2)
    (v : ∀ i, Valid (center i) x y (u i)) (j : Fin g) : near (allShift x y u) j ↔ near x j := by
  by_cases h : ∃ i : Fin g, near x i
  · obtain ⟨i,hi⟩ := h
    rw [allShift_single hi]
    have hit : near (x+singleShift (center i) x y (u i)) i := (in_support hy (v i)).mpr hi
    exact ⟨fun a => near_unique a hit ▸ hi,fun a => near_unique a hi ▸ hit⟩
  push Not at h
  rw [allShift_none h]

def opened (g : ℕ) : Set Plane := {p | |p.1| ≤ radius g ∧ |p.2|≤capHeight g p.1 ∧
    ∀ i : Fin g, p.2 ≤ notch |p.1-center i|}

private theorem membership {g : ℕ} {x y : ℝ} {u : Fin g → Bank}
    (q : ((x,y),u) ∈ capped g) : (allShift x y u,y) ∈ opened g := by
  obtain ⟨hx,hy,v⟩ := q
  have hy₂ : y≤2 := (le_abs_self y).trans (hy.trans (min_le_left ..))
  have vf : ∀ i, Valid (center i) x y (u i) := fun i => (v i).2
  have keep := allShift_near hy₂ vf
  refine ⟨?_,?_,?_⟩
  · by_cases h : ∃ i : Fin g, near x i
    · obtain ⟨i,hi⟩ := h; exact (near_bound ((keep i).mpr hi)).le
    push Not at h; simpa [allShift_none h] using hx
  · by_cases h : ∃ i : Fin g, near x i
    · obtain ⟨i,hi⟩ := h; rw [cap_flat i ((keep i).mpr hi).le]
      exact hy.trans (min_le_left ..)
    push Not at h; simpa [allShift_none h] using hy
  · intro i
    by_cases h : near x i
    · rw [allShift_single h]; exact image_notch hy₂ (vf i) (v i).1
    exact hy₂.trans (notch_far (le_of_not_gt (fun a => h ((keep i).mp a))))

def openMap (g : ℕ) : C(capped g,opened g) :=
  ⟨fun q => ⟨(allShift q.val.1.1 q.val.1.2 q.val.2,q.val.1.2),membership q.property⟩, by
    apply Continuous.subtype_mk
    unfold allShift singleShift
    have h := coeff_cont
    fun_prop⟩

private theorem open_inj (g : ℕ) : Injective (openMap g) := by
  rintro ⟨⟨⟨x,y⟩,u⟩,hx,hy,hv⟩ ⟨⟨⟨x',y'⟩,u'⟩,hx',hy',hv'⟩ h
  obtain ⟨e,e'⟩ := Prod.mk.inj (congrArg Subtype.val h)
  change y=y' at e'; subst y'
  change allShift x y u=allShift x' y u' at e
  have hy₂ : y≤2 := (le_abs_self y).trans (hy.trans (min_le_left ..))
  have k := allShift_near hy₂ (fun j => (hv j).2)
  have k' := allShift_near hy₂ (fun j => (hv' j).2)
  have equiv (i : Fin g) : near x i ↔ near x' i := by rw [←k,←k',e]
  have suffices' (xx : x=x') (hc : ∀ i, (u i:ℝ)=(u' i:ℝ)) :
      (((x,y),u) : Plane × (Fin g → Bank))=((x',y),u') := by
    subst x'; congr 1; funext i; exact Subtype.ext (hc i)
  apply Subtype.ext
  by_cases hn : ∃ i : Fin g, near x i
  · obtain ⟨i,a⟩ := hn
    rw [allShift_single a,allShift_single ((equiv i).mp a)] at e
    obtain ⟨xx,ui⟩ := Stretch.injective hy₂ (hv i).2 (hv' i).2 (hv i).1 e
    change x=x' at xx; apply suffices' xx; subst x'
    intro j; by_cases hj : j=i
    · simpa [hj] using ui
    apply code_unique _ (hv j).2 (hv' j).2
    rintro rfl; apply hj
    apply near_unique (i := j) _ a
    simp [near]
  push Not at hn
  rw [allShift_none hn,allShift_none (fun i a => hn i ((equiv i).mpr a))] at e
  apply suffices' e; subst x'; intro j
  exact code_unique (by rintro rfl; exact hn j (by simp [near])) (hv j).2 (hv' j).2

private theorem far_hole {x c y : ℝ} (h : B≤|x-c|) : 0≤(x-c)^2+y^2-1 := by
  have H := (sq_le_sq₀ (by norm_num : (0:ℝ)≤3/2) (abs_nonneg _)).mpr h
  rw [sq_abs] at H; nlinarith [sq_nonneg y]

private theorem open_surj (g : ℕ) : Surjective (openMap g) := by
  rintro ⟨⟨X,y⟩,hX,hy,hn⟩
  have hy₂ : y≤2 := (le_abs_self y).trans (hy.trans (min_le_left ..))
  by_cases H : ∃ i : Fin g, near X i
  · obtain ⟨i,hi⟩ := H
    obtain ⟨x,u,hv,ho,he⟩ := preimage hy₂ (hn i)
    have nx : near x i := (in_support hy₂ hv).mp (he ▸ hi)
    classical
    let codes (j : Fin g) : Bank := if j=i then u else (code_exists x (center j) y).choose
    have ci : codes i=u := by simp [codes]
    have vc (j : Fin g) : Valid (center j) x y (codes j) := by
      by_cases h : j=i
      · subst j; simpa [ci] using hv
      simpa [codes,h] using (code_exists x (center j) y).choose_spec
    refine ⟨⟨((x,y),codes),(near_bound nx).le,?_,?_⟩,?_⟩
    · rw [cap_flat i nx.le]; exact hy.trans (min_le_left ..)
    · intro j; refine ⟨?_,vc j⟩
      by_cases h : j=i
      · subst j; exact ho
      exact far_hole (le_of_not_gt (fun a => h (near_unique a nx)))
    · apply Subtype.ext
      change (allShift x y codes,y)=(X,y)
      rw [allShift_single nx,ci,he]
  push Not at H
  let u (j : Fin g) : Bank := (code_exists X (center j) y).choose
  refine ⟨⟨((X,y),u),hX,hy,fun j => ⟨far_hole (le_of_not_gt (H j)),(code_exists X (center j) y).choose_spec⟩⟩,?_⟩
  apply Subtype.ext
  change (allShift X y u,y)=(X,y)
  rw [allShift_none H]

/-- Global planar chart opening all the vertical slits simultaneously. -/
def openEquiv (g : ℕ) : capped g ≃ₜ opened g := by
  letI : CompactSpace (capped g) := (capEquiv g).compactSpace
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (openMap g) ⟨open_inj g,open_surj g⟩) (openMap g).continuous

end EmbeddedSurfaces.Geometry.Seed.CutBall
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.openEquiv
