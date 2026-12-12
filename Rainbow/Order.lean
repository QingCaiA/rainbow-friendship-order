import Rainbow.FanGraph
import Rainbow.Simultaneous
import Rainbow.MassBound

/-!
# The prescribed-count order for every fixed nonempty friendship graph
The copy relation is on unordered edges. No monotonicity of realizability
for a single host order is needed.
-/
open Filter Finset
namespace Rainbow.Graph
open Layer

theorem wind_upper :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → Universal univ (Wind t) k ⌈800 * scale k⌉₊ := by
  filter_upwards [upper, eventually_ge_atTop 1] with k hu hk
  intro t ht n hn w hw
  have hn' : 800 * scale k ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  obtain ⟨c,hs,he,hc⟩ := realize hk (hu n hn' w hw)
  exact ⟨c,hs,he,fun f => hc 3 le_rfl (fan_ring hs ht ((wind_iff hs t).mp f))⟩

/-- One feasible vector at the bad order forces the entire rainbow graph
in every realization, including distinct colours across blades. -/
theorem wind_forcing (t : ℕ) : ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊scale k / L⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → Copy c univ (Wind t) := by
  obtain ⟨L,hl,ev⟩ := eventual_strong (quadratic (5*t+13)) (logarithmic (5*t+13))
  refine ⟨L,hl,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with k h hk
  obtain ⟨_,b,A,w,B,ws,bp,sq,ba,ns,wa,wb,large⟩ := h
  refine ⟨w,ws,any_budget hk w ws,?_⟩
  rintro c ⟨sym,hw⟩
  have H : Caps c univ B b A :=
    ⟨sym,bp,sq,fun i => (hw i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hw i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  have hm : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl fun i _ => hw i
  apply (wind_iff sym t).mpr
  by_contra bad
  have low := windmill_mass H bad ba (by simpa using ns)
  rw [card_univ,Fintype.card_fin,hm] at low
  push_cast at low
  linarith only [large,low,show 0 ≤ ∑ i ∈ B, (w i:ℝ) from sum_nonneg fun _ _ => Nat.cast_nonneg _]

theorem friendship_order (t : ℕ) (ht : 1 ≤ t) : ∃ L : ℕ, 0 < L ∧
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, IsLeast {n | Universal univ (Wind t) k n} N ∧
      scale k / L < N ∧ (N:ℝ) ≤ 801*scale k := by
  classical
  obtain ⟨L,hL,hit⟩ := wind_forcing t
  refine ⟨L,hL,?_⟩
  filter_upwards [wind_upper,hit,scale_large.eventually (eventually_ge_atTop 1)]
    with k hu hl hs
  have up := hu t ht
  have ex : ∃ N : ℕ, Universal univ (Wind t) k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,?_⟩
  · apply (Nat.floor_lt (by positivity)).mp
    by_contra! low
    obtain ⟨w,ws,_,force⟩ := hl
    obtain ⟨c,sym,m,free⟩ := Nat.find_spec ex _ low w ws
    exact free (force c ⟨sym,m⟩)
  · have hn : (Nat.find ex : ℝ) ≤ ↑⌈800 * scale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 800 * scale k)
    linarith only [hn,h,hs]

theorem three_blades : ∃ L : ℕ, 0 < L ∧
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, IsLeast {n | Universal univ (Wind 3) k n} N ∧
      scale k / L < N ∧ (N:ℝ) ≤ 801*scale k :=
  friendship_order 3 (by decide)

theorem wind_degeneracy (t : ℕ) (ht : 1 ≤ t) : DegeneracyTwo (Wind t) univ := by
  let i : Fin t := ⟨0, ht⟩
  have ends (a : Fin t × Bool) :
      univ.filter (Wind t (some a)) = {none, some (a.1, !a.2)} := by
    ext x
    rcases a with ⟨j,b⟩
    rcases x with _|⟨k,d⟩
    · simp [Wind]
    cases b <;> cases d <;> simp [Wind] <;> exact eq_comm
  constructor
  · intro T _ ne
    by_cases h : ∃ a, some a ∈ T
    · obtain ⟨a,ha⟩ := h
      refine ⟨_,ha,(card_le_card (filter_subset_filter _ (subset_univ _))).trans ?_⟩
      rw [ends]
      simp
    have sub : T ⊆ {none} := by
      rintro (_|a) ha
      · simp
      · exact (h ⟨a,ha⟩).elim
    obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,(card_filter_le _ _).trans ((card_le_card sub).trans (by simp))⟩
  refine ⟨univ,Subset.rfl,univ_nonempty,?_⟩
  rintro (_|a) _
  · have sub : ({some (i,false), some (i,true)} : Finset (Option (Fin t × Bool))) ⊆
        univ.filter (Wind t none) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp [Wind]
      rw [mem_singleton.mp hx]
      simp [Wind]
    exact le_trans (by simp) (card_le_card sub)
  rw [ends]
  simp

end Rainbow.Graph
