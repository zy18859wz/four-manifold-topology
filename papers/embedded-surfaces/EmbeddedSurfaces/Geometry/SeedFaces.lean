import EmbeddedSurfaces.Geometry.SeedSpine
import Mathlib.Analysis.Convex.Contractible

/-! Four closed triangular faces of the real polynomial double, their
parametrizations and the precise identifications along their edges. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.Faces

abbrev Axis (g : ℕ) := Icc (-(radius g)) (radius g)
abbrev Rectangle (g : ℕ) := Axis g × unitInterval
def roof (g : ℕ) (x : ℝ) := Real.sqrt ((radius g)^2-x^2)
theorem roof_sq {g : ℕ} (x : Axis g) : (roof g x)^2 = (radius g)^2-(x:ℝ)^2 :=
  Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr (by simpa [abs_of_pos (radius_pos g)] using abs_le.mpr x.property)))
theorem floor_nonneg (g : ℕ) (x : ℝ) : 0 ≤ envelope g x := by
  induction g with
  | zero => rfl
  | succ g h => exact h.trans (le_max_left ..)
theorem floor_root {g : ℕ} {x : ℝ} (h : 0 < envelope g x) :
    ∃ i : Fin g, hole i (x,envelope g x) = 0 := by
  let y := envelope g x
  have hD : (x,y) ∈ domain g := by
    refine ⟨?_,(holes_iff g _ _).mpr (le_of_eq (abs_of_pos h).symm)⟩
    -- A positive floor is one of the positive hole semicircles.
    have entry (n : ℕ) : envelope n x = 0 ∨ ∃ i : Fin n, envelope n x =
        Real.sqrt (1-(x-center i)^2) := by
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        change max (envelope n x) (Real.sqrt (1-(x-3*((n:ℝ)+1))^2)) = 0 ∨ _
        by_cases e : Real.sqrt (1-(x-3*((n:ℝ)+1))^2) ≤ envelope n x
        · rw [max_eq_left e]
          rcases ih with hz | ⟨i,hi⟩
          · exact Or.inl hz
          · exact Or.inr ⟨i.castSucc,show max _ _ = _ from (max_eq_left e).trans hi⟩
        · exact Or.inr ⟨Fin.last n,max_eq_right (le_of_not_ge e)⟩
    rcases entry g with hh | ⟨i,hi⟩
    · exact False.elim (ne_of_gt h hh)
    · have hp := Real.sqrt_pos.mp (hi ▸ h)
      have sq := Real.sq_sqrt hp.le
      have zero : hole i (x,y) = 0 := by dsimp [hole,y]; rw [hi,sq]; ring
      exact (hole_inside zero.le).le
  have hs : (x,y) ∈ spine g := ⟨hD,abs_of_pos h⟩
  exact (spine_description g _ |>.mp hs).resolve_left (fun z => h.ne' z.1)

theorem height_gap {g : ℕ} (x : Axis g) :
    envelope g x ≤ roof g x ∧ (envelope g x = roof g x ↔ |(x:ℝ)| = radius g) := by
  have hr := roof_sq x
  have hR := radius_pos g
  have hp := Real.sqrt_nonneg ((radius g)^2-(x:ℝ)^2)
  change 0 ≤ roof g x at hp
  rcases (floor_nonneg g x).eq_or_lt with hz | hy
  · rw [←hz]
    refine ⟨hp,?_⟩
    constructor
    · intro e
      apply ((sq_eq_sq_iff_abs_eq_abs _ _).mp ?_).trans (abs_of_pos hR)
      rw [← e] at hr
      nlinarith
    · intro e
      have hsq := congrArg (fun z : ℝ => z^2) e
      rw [sq_abs] at hsq
      nlinarith
  · obtain ⟨i,hi⟩ := floor_root hy
    have ho := hole_inside hi.le
    change 0 < (radius g)^2-(x:ℝ)^2-(envelope g x)^2 at ho
    have hlt : envelope g x < roof g x := by nlinarith
    refine ⟨hlt.le,iff_of_false (ne_of_lt hlt) ?_⟩
    intro e
    have hsq := congrArg (fun z : ℝ => z^2) e
    rw [sq_abs] at hsq
    nlinarith [sq_nonneg (envelope g x)]

def ordinate {g : ℕ} (p : Rectangle g) : ℝ :=
  envelope g p.1 + p.2.val*(roof g p.1-envelope g p.1)
theorem ordinate_bounds {g : ℕ} (p : Rectangle g) :
    envelope g p.1 ≤ ordinate p ∧ ordinate p ≤ roof g p.1 := by
  obtain ⟨h,_⟩ := height_gap p.1
  unfold ordinate
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg p.2.property.1 (sub_nonneg.mpr h))
  · nlinarith [mul_nonneg (sub_nonneg.mpr p.2.property.2) (sub_nonneg.mpr h)]

attribute [local fun_prop] envelope_continuous

@[local fun_prop] private theorem ordinate_cont (g : ℕ) : Continuous (@ordinate g) := by
  unfold ordinate roof
  fun_prop (disch := exact envelope_continuous _)

def signed (b : Bool) (x : ℝ) : ℝ := if b then x else -x
@[simp] theorem abs_signed (b : Bool) (x : ℝ) : |signed b x| = |x| := by cases b <;> simp [signed]
@[simp] theorem sq_signed (b : Bool) (x : ℝ) : (signed b x)^2 = x^2 := by cases b <;> simp [signed]
@[local fun_prop] private theorem signed_cont (b : Bool) : Continuous (signed b) := by
  cases b
  · exact continuous_id.neg
  · exact continuous_id
theorem floor_mem {g : ℕ} (a : Bool) (p : Rectangle g) :
    (p.1.val,signed a (ordinate p)) ∈ domain g := by
  obtain ⟨lo,hi⟩ := ordinate_bounds p
  have hn := (floor_nonneg g p.1).trans lo
  refine ⟨?_,(holes_iff g _ _).mpr (by simpa [abs_of_nonneg hn] using lo)⟩
  change 0 ≤ (radius g)^2-p.1.val^2-(signed a (ordinate p))^2
  rw [sq_signed,← roof_sq]
  exact sub_nonneg.mpr (sq_le_sq' (by linarith [Real.sqrt_nonneg ((radius g)^2-p.1.val^2)]) hi)

@[local fun_prop] private theorem profile_cont (g : ℕ) : Continuous (profile g) := (profile_smooth g).continuous

def face {g : ℕ} (a b : Bool) : C(Rectangle g,surface g) where
  toFun p := ⟨(p.1.val,signed a (ordinate p),signed b (Real.sqrt (profile g (p.1.val,signed a (ordinate p))))),by
    change (signed b _)^2 - profile g (p.1.val,signed a (ordinate p)) = 0
    rw [sq_signed,Real.sq_sqrt ((profile_nonneg_iff _ _).mpr (floor_mem a p)),sub_self]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop (disch := first | exact signed_cont _ | exact ordinate_cont _ | exact (profile_smooth _).continuous)

def quadrant {g : ℕ} (a b : Bool) : Set (surface g) := {q |
  signed a |q.val.2.1| = q.val.2.1 ∧ signed b |q.val.2.2| = q.val.2.2}

private theorem select (x : ℝ) : ∃ b : Bool, signed b |x| = x := by
  by_cases h : 0 ≤ x
  · exact ⟨true,abs_of_nonneg h⟩
  · exact ⟨false,by simp [signed,abs_of_neg (lt_of_not_ge h)]⟩

theorem quadrants_cover {g : ℕ} (q : surface g) : ∃ a b, q ∈ quadrant a b := by
  obtain ⟨a,ha⟩ := select q.val.2.1
  obtain ⟨b,hb⟩ := select q.val.2.2
  exact ⟨a,b,ha,hb⟩

private theorem ordinate_values {g : ℕ} {x : Axis g} {y : ℝ} (lo : envelope g x ≤ y)
    (hi : y ≤ roof g x) : ∃ t : unitInterval, ordinate (x,t) = y := by
  rcases (height_gap x).1.eq_or_lt with he | he
  · exact ⟨0,by change envelope g x + 0*_ = y; simpa using (le_antisymm lo (hi.trans he.ge))⟩
  · let t := (y-envelope g x)/(roof g x-envelope g x)
    have hp := sub_pos.mpr he
    refine ⟨⟨t,div_nonneg (sub_nonneg.mpr lo) hp.le,(div_le_one hp).mpr (sub_le_sub_right hi _)⟩,?_⟩
    change envelope g x + (y-envelope g x)/(roof g x-envelope g x)*(roof g x-envelope g x) = y
    rw [div_mul_cancel₀ _ hp.ne']; ring

private theorem signed_abs (b : Bool) {x : ℝ} (h : 0 ≤ x) : signed b |signed b x| = signed b x := by
  rw [abs_signed,abs_of_nonneg h]

theorem range_face {g : ℕ} (a b : Bool) : range (@face g a b) = quadrant a b := by
  ext q; constructor
  · rintro ⟨p,rfl⟩
    exact ⟨signed_abs a ((floor_nonneg _ _).trans (ordinate_bounds p).1),signed_abs b (Real.sqrt_nonneg _)⟩
  · rintro ⟨ha,hb⟩
    have hz : q.val.2.2^2 = profile g (xy q.val) := sub_eq_zero.mp q.property
    have hD := (profile_nonneg_iff g (xy q.val)).mp (hz ▸ sq_nonneg _)
    have ho := hD.1
    change 0 ≤ (radius g)^2-q.val.1^2-q.val.2.1^2 at ho
    have hx : |q.val.1| ≤ radius g := by
      have := sq_le_sq.mp (show q.val.1^2 ≤ (radius g)^2 by nlinarith [sq_nonneg q.val.2.1])
      simpa [abs_of_pos (radius_pos g)] using this
    let x : Axis g := ⟨q.val.1,abs_le.mp hx⟩
    have lo : envelope g x ≤ |q.val.2.1| := (holes_iff g _ _).mp hD.2
    have hi : |q.val.2.1| ≤ roof g x := by
      have hr := roof_sq x
      have hn := Real.sqrt_nonneg ((radius g)^2-x.val^2)
      change 0 ≤ roof g x at hn
      change (roof g x)^2 = (radius g)^2-q.val.1^2 at hr
      rw [← abs_of_nonneg hn]
      apply sq_le_sq.mp
      linarith
    obtain ⟨t,ht⟩ := ordinate_values lo hi
    refine ⟨(x,t),Subtype.ext ?_⟩
    change (q.val.1,signed a (ordinate (x,t)),signed b (Real.sqrt (profile g (q.val.1,signed a (ordinate (x,t)))))) = q.val
    rw [ht,ha,show profile g (q.val.1,q.val.2.1) = q.val.2.2^2 from hz.symm,Real.sqrt_sq_eq_abs,hb]

theorem ordinate_same {g : ℕ} (x : Axis g) (s t : unitInterval) :
    ordinate (x,s) = ordinate (x,t) ↔ s=t ∨ |x.val| = radius g := by
  change envelope g x + s.val*_ = envelope g x + t.val*_ ↔ _
  rw [add_right_inj, mul_eq_mul_right_iff]
  simp only [sub_eq_zero,eq_comm (a := roof g x), (height_gap x).2, Subtype.val_inj]

theorem face_eq {g : ℕ} (a b : Bool) (p q : Rectangle g) :
    face a b p = face a b q ↔ p.1=q.1 ∧ (p.2=q.2 ∨ |p.1.val|=radius g) := by
  obtain ⟨x,s⟩ := p
  obtain ⟨y,t⟩ := q
  constructor
  · intro h
    have hxy : x=y := Subtype.ext (congrArg (fun w : surface g => w.val.1) h)
    subst y
    refine ⟨rfl,(ordinate_same x s t).mp ?_⟩
    have H := congrArg (fun w : surface g => |w.val.2.1|) h
    change |signed a (ordinate (x,s))| = |signed a (ordinate (x,t))| at H
    simpa only [abs_signed,abs_of_nonneg ((floor_nonneg _ _).trans (ordinate_bounds _).1)] using H
  · rintro ⟨rfl,h⟩
    have eqn := (ordinate_same x s t).mpr h
    apply Subtype.ext
    change (_,signed a (ordinate (x,s)),signed b (Real.sqrt (profile g (_,signed a (ordinate (x,s)))))) = _
    rw [eqn]; rfl

/-- A closed Euclidean triangle with vertices (-R,0), (R,0) and (0,R). -/
def triangle (g : ℕ) : Set Plane := {q | 0 ≤ q.2 ∧ q.2 ≤ radius g - |q.1|}

private def flatten (g : ℕ) : C(Rectangle g,triangle g) where
  toFun q := ⟨(q.1.val,q.2.val*(radius g-|q.1.val|)),by
    have w := sub_nonneg.mpr (abs_le.mpr q.1.property)
    exact ⟨mul_nonneg q.2.property.1 w,mul_le_of_le_one_left w q.2.property.2⟩⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop

private theorem flatten_surj (g : ℕ) : Surjective (flatten g) := by
  rintro ⟨⟨x,y⟩,hy,hw⟩
  change 0 ≤ y at hy
  change y ≤ radius g - |x| at hw
  let u : Axis g := ⟨x,abs_le.mp (by linarith)⟩
  by_cases h : radius g = |x|
  · exact ⟨(u,0),Subtype.ext (Prod.ext rfl (by change 0*(radius g-|x|)=y; rw [zero_mul]; linarith))⟩
  · have hp : 0 < radius g - |x| := by have := abs_le.mpr u.property; change |x| ≤ radius g at this; grind
    let t : unitInterval := ⟨y/(radius g-|x|),div_nonneg hy hp.le,(div_le_one hp).mpr hw⟩
    exact ⟨(u,t),Subtype.ext (Prod.ext rfl (div_mul_cancel₀ _ hp.ne'))⟩

private theorem flatten_eq {g : ℕ} (p q : Rectangle g) :
    flatten g p = flatten g q ↔ p.1=q.1 ∧ (p.2=q.2 ∨ |p.1.val|=radius g) := by
  obtain ⟨x,s⟩ := p
  obtain ⟨y,t⟩ := q
  rw [Subtype.ext_iff,Prod.ext_iff]
  change x.val=y.val ∧ s.val*(radius g-|x.val|)=t.val*(radius g-|y.val|) ↔ _
  rw [Subtype.val_inj]
  constructor <;> rintro ⟨rfl,h⟩ <;> refine ⟨rfl,?_⟩
  · simpa only [mul_eq_mul_right_iff,Subtype.val_inj,sub_eq_zero,eq_comm (a := radius g)] using h
  · simpa only [mul_eq_mul_right_iff,Subtype.val_inj,sub_eq_zero,eq_comm (a := radius g)] using h

/-- Each actual sign quadrant, including all its edges, is a closed disk. -/
def triangleHomeomorph {g : ℕ} (a b : Bool) : triangle g ≃ₜ quadrant (g := g) a b := by
  let f := flatten g
  have mem (p : Rectangle g) : face a b p ∈ quadrant a b := by rw [←range_face]; exact mem_range_self p
  let h : C(Rectangle g,quadrant (g := g) a b) :=
    ⟨fun p => ⟨face a b p,mem p⟩,(face a b).continuous.subtype_mk mem⟩
  have hs : Surjective h := fun p => by
    have hp : p.val ∈ range (@face g a b) := (Set.ext_iff.mp (range_face a b) p.val).mpr p.property
    obtain ⟨q,hq⟩ := hp
    exact ⟨q,Subtype.ext hq⟩
  have qe : IsQuotientMap f := IsQuotientMap.of_surjective_continuous (flatten_surj g) f.continuous
  have rel (p q : Rectangle g) : f p=f q ↔ h p=h q := by
    exact ((flatten_eq p q).trans (face_eq a b p q).symm).trans (show (h p).val=(h q).val ↔ h p=h q from Subtype.ext_iff.symm)
  have fact : Function.FactorsThrough h f := fun _ _ eqn => (rel _ _).mp eqn
  let k := qe.lift h fact
  have eval (q : Rectangle g) : k (f q) = h q := DFunLike.congr_fun (qe.lift_comp h fact) q 
  have inj : Injective k := by
    intro x y e; obtain ⟨u,rfl⟩ := (flatten_surj g) x; obtain ⟨v,rfl⟩ := (flatten_surj g) y
    exact (rel u v).mpr ((eval u).symm.trans (e.trans (eval v)))
  have surj : Surjective k := fun z => by obtain ⟨w,rfl⟩ := hs z; exact ⟨f w,eval w⟩
  letI : CompactSpace (triangle g) := Function.Surjective.compactSpace f.continuous (flatten_surj g)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k ⟨inj,surj⟩) k.continuous

end EmbeddedSurfaces.Geometry.Seed.Faces
