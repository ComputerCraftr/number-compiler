theory Double_Reverse_Seed97_Width
  imports Double_Reverse_Seed97_Interface.Double_Reverse_Seed97_Interface
begin

text \<open>The initial rows are literal consequences of the physical digit rule.
The later width result explicitly assumes the four birth steps until those
steps are derived from a source-bound two-edge guard.\<close>

definition seed97_tick :: "nat \<Rightarrow> nat list" where
  "seed97_tick t = (reflected_physical_word 2 ^^ t) [7,9]"

lemma seed97_tick_three: "seed97_tick 3 = [2,4,1,4]"
  unfolding seed97_tick_def by code_simp

lemma seed97_four_as_suc: "(4::nat) = Suc 3" by simp

lemma seed97_tick_four: "seed97_tick 4 = [8,2,8,4]"
  unfolding seed97_tick_def by code_simp

text \<open>One overlapping triple at each physical edge is enough for this
four-phase width guard. The sets include both possible unknown inward carries;
they do not encode the interior or any cut-400 driver.\<close>

definition seed97_width_near :: "nat \<Rightarrow> nat list list" where
  "seed97_width_near b = [
    (if b mod 4 = 0 then [241,243,245,247]
     else if b mod 4 = 1 then [482,483,486,487,490,491,494,495]
     else if b mod 4 = 2 then [863,865,867,881,883,889]
     else [172,173,176,177])]"

definition seed97_width_far :: "nat \<Rightarrow> nat list list" where
  "seed97_width_far b = [
    (if b mod 4 = 0 then [414,442,443,486,487,490,491,494,495]
     else if b mod 4 = 1 then [828,863,865,881,883,884,886,889]
     else if b mod 4 = 2 then [165,172,173,176,177]
     else [221,243,245,247])]"

definition seed97_width_birth :: "nat \<Rightarrow> nat" where
  "seed97_width_birth b = (if b mod 4 = 1 \<or> b mod 4 = 2 then 1 else 0)"

definition seed97_width_read :: "nat \<Rightarrow> nat" where
  "seed97_width_read b = (if b mod 4 = 0 then 2 else if b mod 4 = 1 then 4
    else if b mod 4 = 2 then 8 else 1)"

lemma seed97_width_guard_phases:
  assumes "b < 4"
  shows "(if even b then guard_gr_sound (seed97_width_birth b)
            (seed97_width_near b) (seed97_width_near (Suc b))
          else guard_ng_sound (seed97_width_near b) (seed97_width_near (Suc b)))"
    and "(if even b then guard_ng_sound (seed97_width_far b) (seed97_width_far (Suc b))
          else guard_gr_sound (seed97_width_birth b)
            (seed97_width_far b) (seed97_width_far (Suc b)))"
    and "guard_reads_digit (seed97_width_near b) 0 (seed97_width_read b)"
proof -
  have cases: "b = 0 \<or> b = 1 \<or> b = 2 \<or> b = 3" using assms by arith
  show "(if even b then guard_gr_sound (seed97_width_birth b)
            (seed97_width_near b) (seed97_width_near (Suc b))
          else guard_ng_sound (seed97_width_near b) (seed97_width_near (Suc b)))"
    and "(if even b then guard_ng_sound (seed97_width_far b) (seed97_width_far (Suc b))
          else guard_gr_sound (seed97_width_birth b)
            (seed97_width_far b) (seed97_width_far (Suc b)))"
    and "guard_reads_digit (seed97_width_near b) 0 (seed97_width_read b)"
    using cases
    by ((elim disjE; simp_all add: seed97_width_near_def seed97_width_far_def
      seed97_width_birth_def seed97_width_read_def guard_gr_sound_def guard_ng_sound_def
      guard_reads_digit_def ng_step_def gr_step_def gr_birth_def t_pack_def
      t_d0_def t_d1_def t_d2_def t_carry_def decimal_double_bit_def))+
qed

lemma seed97_width_guard_run:
  "length ((reflected_physical_word 2 ^^ k) [2,4,1,4]) =
    4 + (\<Sum>j<k. seed97_width_birth (j mod 4))"
proof -
  have run: "let wt = (reflected_physical_word 2 ^^ k) [2,4,1,4]; b = k mod 4 in
    reflected_decimal wt \<and> wt \<noteq> [] \<and>
    length wt = length [2::nat,4,1,4] + (\<Sum>j<k. seed97_width_birth (j mod 4)) \<and>
    guard_admits (if even b = False then rev wt else wt) (seed97_width_near b) \<and>
    guard_admits (if even b = False then wt else rev wt) (seed97_width_far b) \<and>
    rail_digit False 1 wt k = seed97_width_read b"
  proof (rule guard_cycle_sound[where period=4 and cut=1 and complementary=False])
    show "0 < (4::nat)" "even (4::nat)" "0 < (1::nat)" by simp_all
    show "reflected_decimal [2,4,1,4]" "[2,4,1,4] \<noteq> []" by simp_all
    show "guard_admits (if False then rev [2,4,1,4] else [2,4,1,4]) (seed97_width_near 0)"
      by (simp add: seed97_width_near_def guard_admits_def word_triple_def t_pack_def)
    show "guard_admits (if False then [2,4,1,4] else rev [2,4,1,4]) (seed97_width_far 0)"
      by (simp add: seed97_width_far_def guard_admits_def word_triple_def t_pack_def)
  next
    fix b :: nat assume b: "b < 4"
    show "if even b = False then guard_ng_sound (seed97_width_near b) (seed97_width_near (Suc b))
      else guard_gr_sound (seed97_width_birth b) (seed97_width_near b) (seed97_width_near (Suc b))"
      using seed97_width_guard_phases(1)[OF b] by simp
  next
    fix b :: nat assume b: "b < 4"
    show "if even b = False then guard_gr_sound (seed97_width_birth b) (seed97_width_far b) (seed97_width_far (Suc b))
      else guard_ng_sound (seed97_width_far b) (seed97_width_far (Suc b))"
      using seed97_width_guard_phases(2)[OF b] by simp
  next
    show "guard_subset (seed97_width_near 4) (seed97_width_near 0)"
      by (simp add: seed97_width_near_def guard_subset_def)
  next
    show "guard_subset (seed97_width_far 4) (seed97_width_far 0)"
      by (simp add: seed97_width_far_def guard_subset_def)
  next
    fix b :: nat assume b: "b < 4"
    show "guard_reads_digit (seed97_width_near b) (1 - 1) (seed97_width_read b)"
      using seed97_width_guard_phases(3)[OF b] by simp
  qed
  show ?thesis using run by (simp add: Let_def)
qed

lemma seed97_width_four_phase_conditional:
  assumes grow0: "\<And>q. length (seed97_tick (4*q+4)) = length (seed97_tick (4*q+3))"
      and grow1: "\<And>q. length (seed97_tick (4*q+5)) = Suc (length (seed97_tick (4*q+4)))"
      and grow2: "\<And>q. length (seed97_tick (4*q+6)) = Suc (length (seed97_tick (4*q+5)))"
      and grow3: "\<And>q. length (seed97_tick (4*q+7)) = length (seed97_tick (4*q+6))"
  shows "length (seed97_tick (4*q+3)) = 2*q+4"
    and "length (seed97_tick (4*q+4)) = 2*q+4"
    and "length (seed97_tick (4*q+5)) = 2*q+5"
    and "length (seed97_tick (4*q+6)) = 2*q+6"
proof -
  have base: "length (seed97_tick (4*q+3)) = 2*q+4" for q
  proof (induction q)
    case 0
    then show ?case by (simp add: seed97_tick_three)
  next
    case (Suc q)
    have "length (seed97_tick (4*q+7)) = 2*q+6"
      using grow0[of q] grow1[of q] grow2[of q] grow3[of q] Suc.IH by simp
    then show ?case by (simp add: algebra_simps)
  qed
  show "length (seed97_tick (4*q+3)) = 2*q+4" by (rule base)
  show "length (seed97_tick (4*q+4)) = 2*q+4" using grow0[of q] base[of q] by simp
  show "length (seed97_tick (4*q+5)) = 2*q+5" using grow0[of q] grow1[of q] base[of q] by simp
  show "length (seed97_tick (4*q+6)) = 2*q+6" using grow0[of q] grow1[of q] grow2[of q] base[of q] by simp
qed

lemma seed97_tick_after_three:
  "seed97_tick (k+3) = (reflected_physical_word 2 ^^ k) [2,4,1,4]"
  using seed97_tick_three
  by (simp add: seed97_tick_def funpow_add comp_apply)

lemma seed97_width_step:
  "length (seed97_tick (k+4)) = length (seed97_tick (k+3)) + seed97_width_birth (k mod 4)"
proof -
  note a = seed97_width_guard_run[of "Suc k"]
  note b = seed97_width_guard_run[of k]
  have shift: "k+4 = Suc k+3" by arith
  show ?thesis by (simp only: shift seed97_tick_after_three a b sum.lessThan_Suc add.assoc)
qed

theorem seed97_width_four_phase:
  "length (seed97_tick (4*q+3)) = 2*q+4"
  "length (seed97_tick (4*q+4)) = 2*q+4"
  "length (seed97_tick (4*q+5)) = 2*q+5"
  "length (seed97_tick (4*q+6)) = 2*q+6"
proof -
  have s0: "length (seed97_tick (4*q+4)) = length (seed97_tick (4*q+3))" for q
    using seed97_width_step[of "4*q"] by (simp add: seed97_width_birth_def)
  have s1: "length (seed97_tick (4*q+5)) = Suc (length (seed97_tick (4*q+4)))" for q
    using seed97_width_step[of "4*q+1"] by (simp only: mod_mult_self3 mod_mult_self4; simp add: seed97_width_birth_def add.assoc add.commute add.left_commute)
  have s2: "length (seed97_tick (4*q+6)) = Suc (length (seed97_tick (4*q+5)))" for q
    using seed97_width_step[of "4*q+2"] by (simp only: mod_mult_self3 mod_mult_self4; simp add: seed97_width_birth_def add.assoc add.commute add.left_commute)
  have s3: "length (seed97_tick (4*q+7)) = length (seed97_tick (4*q+6))" for q
    using seed97_width_step[of "4*q+3"] by (simp only: mod_mult_self3 mod_mult_self4; simp add: seed97_width_birth_def add.assoc add.commute add.left_commute)
  show "length (seed97_tick (4*q+3)) = 2*q+4"
    and "length (seed97_tick (4*q+4)) = 2*q+4"
    and "length (seed97_tick (4*q+5)) = 2*q+5"
    and "length (seed97_tick (4*q+6)) = 2*q+6"
    using seed97_width_four_phase_conditional[OF s0 s1 s2 s3, of q] by simp_all
qed

corollary seed97_width_by_remainder:
  assumes "0 < q"
  shows "length (seed97_tick (4*q)) = 2*q+2"
    and "length (seed97_tick (4*q+1)) = 2*q+3"
    and "length (seed97_tick (4*q+2)) = 2*q+4"
    and "length (seed97_tick (4*q+3)) = 2*q+4"
proof -
  obtain n where q: "q = Suc n" using assms by (cases q) auto
  show "length (seed97_tick (4*q)) = 2*q+2"
    using seed97_width_four_phase(2)[of n] by (simp add: q algebra_simps)
  show "length (seed97_tick (4*q+1)) = 2*q+3"
    using seed97_width_four_phase(3)[of n] by (simp add: q algebra_simps)
  show "length (seed97_tick (4*q+2)) = 2*q+4"
    using seed97_width_four_phase(4)[of n] by (simp add: q algebra_simps)
  show "length (seed97_tick (4*q+3)) = 2*q+4"
    by (rule seed97_width_four_phase(1))
qed

ML \<open>
  val checked = @{thms seed97_tick_three seed97_tick_four seed97_width_guard_phases seed97_width_guard_run
    seed97_width_four_phase_conditional seed97_tick_after_three seed97_width_step
    seed97_width_four_phase seed97_width_by_remainder};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Seed 97 width proof depends on an oracle or skipped proof";
\<close>

end
