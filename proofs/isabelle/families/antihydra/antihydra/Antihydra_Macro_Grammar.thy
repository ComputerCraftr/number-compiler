theory Antihydra_Macro_Grammar
  imports Antihydra_Affine_Certificate
begin

text \<open>The compressed support grammar is retained before any prime or
cyclotomic evaluation.  F/0 is an observation with zero physical ticks.\<close>

datatype ah_port = PA0 | PA1 | PB0 | PB1 | PC0 | PC1 |
  PD0 | PD1 | PE0 | PE1 | PF0 | PF1

fun port_move :: "ah_port \<Rightarrow> int" where
  "port_move PA0 = 1" | "port_move PA1 = 1"
| "port_move PB0 = -1" | "port_move PB1 = -1"
| "port_move PC0 = -1" | "port_move PC1 = -1"
| "port_move PD0 = -1" | "port_move PD1 = -1"
| "port_move PE0 = -1" | "port_move PE1 = 1"
| "port_move PF0 = 0" | "port_move PF1 = 1"

type_synonym port_run = "ah_port \<times> nat"
type_synonym port_word = "port_run list"

fun run_ticks :: "port_run \<Rightarrow> nat" where
  "run_ticks (p,n) = (if p=PF0 then 0 else n)"

fun run_shift :: "port_run \<Rightarrow> int" where
  "run_shift (p,n) = port_move p * int n"

definition word_ticks :: "port_word \<Rightarrow> nat" where
  "word_ticks w = sum_list (map run_ticks w)"

definition word_shift :: "port_word \<Rightarrow> int" where
  "word_shift w = sum_list (map run_shift w)"

lemma word_effect_append [simp]:
  "word_ticks (u@v) = word_ticks u + word_ticks v"
  "word_shift (u@v) = word_shift u + word_shift v"
  by (simp_all add: word_ticks_def word_shift_def)

definition run_port :: "port_run \<Rightarrow> int \<times> nat \<Rightarrow> int \<times> nat" where
  "run_port r ht = (fst ht + run_shift r, snd ht + run_ticks r)"

lemma run_same_port_composes:
  "run_port (p,m+n) ht = run_port (p,n) (run_port (p,m) ht)"
  by (cases ht; cases p; simp add: run_port_def algebra_simps)

definition sweep_word :: "nat \<Rightarrow> port_word" where
  "sweep_word j = [(PE0,1),(PF1,1),(PA1,3*j+1),(PA0,1),(PB0,1),
    (PC1,3*j+2),(PC0,1),(PD1,1),(PB1,1),(PE1,2)]"

fun sweep_prefix :: "nat \<Rightarrow> port_word" where
  "sweep_prefix 0 = []"
| "sweep_prefix (Suc c) = sweep_prefix c @ sweep_word c"

lemma one_sweep_effect:
  "word_ticks (sweep_word j) = 6*j+12"
  "word_shift (sweep_word j) = -2"
  by (simp_all add: sweep_word_def word_ticks_def word_shift_def algebra_simps)

theorem repeated_sweep_effect:
  "word_ticks (sweep_prefix c) = 3*c^2+9*c"
  "word_shift (sweep_prefix c) = -2*int c"
proof (induct c)
  case 0
  then show "word_ticks (sweep_prefix 0) = 3*0^2+9*0"
    "word_shift (sweep_prefix 0) = -2*int 0"
    by (simp_all add: word_ticks_def word_shift_def)
next
  case (Suc c)
  show "word_ticks (sweep_prefix (Suc c)) = 3*(Suc c)^2+9*(Suc c)"
    using Suc one_sweep_effect[of c] by (simp add: algebra_simps power2_eq_square)
  show "word_shift (sweep_prefix (Suc c)) = -2*int (Suc c)"
    using Suc one_sweep_effect[of c] by simp
qed

definition suffix_v :: "nat \<Rightarrow> port_word" where
  "suffix_v k = [(PE0,1),(PF1,1),(PA1,3*k-2),(PA0,1),(PB0,1),
    (PC1,3*k-1),(PC0,1),(PD1,1)]"

definition suffix_w :: "bool \<Rightarrow> nat \<Rightarrow> port_word" where
  "suffix_w odd_branch k = [(PE0,1),(PF1,1),
    (PA1,if odd_branch then 2 else 1),(PA0,1),(PB1,1),(PE1,3*k+1)]"

definition odd_suffix :: "nat \<Rightarrow> port_word" where
  "odd_suffix k = suffix_v k @ [(PB1,1)] @ suffix_w True k"

definition odd_terminal_suffix :: "nat \<Rightarrow> port_word" where
  "odd_terminal_suffix k = suffix_v k @ [(PB1,1),(PE0,1),(PF0,1)]"

definition even_suffix :: "nat \<Rightarrow> nat \<Rightarrow> port_word" where
  "even_suffix a k = suffix_v k @
    [(PB0,1),(PC1,a),(PC0,1),(PD0,1),(PA0,1),(PB1,1),(PE1,a+3)] @
    suffix_w False k"

lemma suffix_effects:
  assumes "1 \<le> k"
  shows "word_ticks (odd_suffix k) = 9*k+11"
    "word_shift (odd_suffix k) = 3*int k-1"
    "word_ticks (odd_terminal_suffix k) = 6*k+5"
    "word_shift (odd_terminal_suffix k) = -5"
    "word_ticks (even_suffix a k) = 2*a+9*k+17"
    "word_shift (even_suffix a k) = 3*int k-1"
  using assms
  by (simp_all add: odd_suffix_def odd_terminal_suffix_def even_suffix_def
      suffix_v_def suffix_w_def word_ticks_def word_shift_def algebra_simps)

definition odd_macro_word :: "nat \<Rightarrow> port_word" where
  "odd_macro_word k = sweep_prefix (k-1) @ odd_suffix k"

definition odd_terminal_word :: "nat \<Rightarrow> port_word" where
  "odd_terminal_word k = sweep_prefix (k-1) @ odd_terminal_suffix k"

definition even_macro_word :: "nat \<Rightarrow> nat \<Rightarrow> port_word" where
  "even_macro_word a k = sweep_prefix (k-1) @ even_suffix a k"

theorem macro_grammar_clock_roofs:
  assumes "1 \<le> k"
  shows "word_ticks (odd_macro_word k) = 3*k^2+12*k+5"
    "word_shift (odd_macro_word k) = int k+1"
    "word_ticks (odd_terminal_word k) = 3*k^2+9*k-1"
    "word_shift (odd_terminal_word k) = 2-int (2*k+5)"
    "word_ticks (even_macro_word a k) = 2*a+3*k^2+12*k+11"
    "word_shift (even_macro_word a k) = int k+1"
proof -
  obtain c where k: "k = Suc c"
    using assms by (cases k) auto
  show "word_ticks (odd_macro_word k) = 3*k^2+12*k+5"
    "word_shift (odd_macro_word k) = int k+1"
    "word_ticks (odd_terminal_word k) = 3*k^2+9*k-1"
    "word_shift (odd_terminal_word k) = 2-int (2*k+5)"
    "word_ticks (even_macro_word a k) = 2*a+3*k^2+12*k+11"
    "word_shift (even_macro_word a k) = int k+1"
    using repeated_sweep_effect[of c]
      suffix_effects[of "Suc c"]
    by (simp_all add: k odd_macro_word_def odd_terminal_word_def
        even_macro_word_def power2_eq_square algebra_simps)
qed

fun port_control :: "ah_port \<Rightarrow> ah_state" where
  "port_control PA0 = StateA" | "port_control PA1 = StateA"
| "port_control PB0 = StateB" | "port_control PB1 = StateB"
| "port_control PC0 = StateC" | "port_control PC1 = StateC"
| "port_control PD0 = StateD" | "port_control PD1 = StateD"
| "port_control PE0 = StateE" | "port_control PE1 = StateE"
| "port_control PF0 = StateF" | "port_control PF1 = StateF"

fun port_symbol :: "ah_port \<Rightarrow> ah_symbol" where
  "port_symbol PA0 = Blank" | "port_symbol PA1 = Mark"
| "port_symbol PB0 = Blank" | "port_symbol PB1 = Mark"
| "port_symbol PC0 = Blank" | "port_symbol PC1 = Mark"
| "port_symbol PD0 = Blank" | "port_symbol PD1 = Mark"
| "port_symbol PE0 = Blank" | "port_symbol PE1 = Mark"
| "port_symbol PF0 = Blank" | "port_symbol PF1 = Mark"

fun observed_port :: "ah_configuration \<Rightarrow> ah_port" where
  "observed_port c = (case (ah_control c, ah_read c) of
      (StateA,Blank) \<Rightarrow> PA0 | (StateA,Mark) \<Rightarrow> PA1
    | (StateB,Blank) \<Rightarrow> PB0 | (StateB,Mark) \<Rightarrow> PB1
    | (StateC,Blank) \<Rightarrow> PC0 | (StateC,Mark) \<Rightarrow> PC1
    | (StateD,Blank) \<Rightarrow> PD0 | (StateD,Mark) \<Rightarrow> PD1
    | (StateE,Blank) \<Rightarrow> PE0 | (StateE,Mark) \<Rightarrow> PE1
    | (StateF,Blank) \<Rightarrow> PF0 | (StateF,Mark) \<Rightarrow> PF1)"

lemma observed_port_components [simp]:
  "port_control (observed_port c) = ah_control c"
  "port_symbol (observed_port c) = ah_read c"
  by (cases "ah_control c"; cases "ah_read c"; simp)+

lemma literal_table_has_port_move:
  assumes "\<not> ah_halted c"
  shows "ah_head (ah_step c) = ah_head c + port_move (observed_port c)"
  using assms
  by (cases "ah_control c"; cases "ah_read c";
      simp add: ah_step_def ah_read_def)

definition port_left :: "ah_port \<Rightarrow> nat" where
  "port_left p = (if port_move p < 0 then 1 else 0)"

definition port_right :: "ah_port \<Rightarrow> nat" where
  "port_right p = (if 0 < port_move p then 1 else 0)"

lemma literal_table_has_directional_clock:
  assumes "\<not> ah_halted c" "observed_port c \<noteq> PF0"
  shows "ah_left (ah_step c) = ah_left c + port_left (observed_port c) \<and>
    ah_right (ah_step c) = ah_right c + port_right (observed_port c)"
  using assms
  by (cases "ah_control c"; cases "ah_read c";
      simp_all add: ah_step_def port_left_def port_right_def ah_read_def)

fun expand_run :: "port_run \<Rightarrow> ah_port list" where
  "expand_run (p,n) = (if p=PF0 then [] else replicate n p)"

definition expand_word :: "port_word \<Rightarrow> ah_port list" where
  "expand_word w = concat (map expand_run w)"

lemma expand_run_has_no_halt_port:
  "PF0 \<notin> set (expand_run r)"
  by (cases r; simp)

lemma expand_word_has_no_halt_port:
  "PF0 \<notin> set (expand_word w)"
  by (induct w; simp_all add: expand_word_def expand_run_has_no_halt_port)

lemma expand_run_length [simp]:
  "length (expand_run r) = run_ticks r"
  by (cases r; simp)

lemma sum_replicated_port:
  "sum_list (map port_move (replicate n p)) = int n * port_move p"
  by (induct n) (simp_all add: algebra_simps)

lemma expand_run_shift [simp]:
  "sum_list (map port_move (expand_run r)) = run_shift r"
proof (cases r)
  case (Pair p n)
  then show ?thesis
  proof (cases "p = PF0")
    case True
    then show ?thesis using Pair by simp
  next
    case False
    have "sum_list (map port_move (expand_run r)) =
        sum_list (map port_move (replicate n p))"
      using Pair False by simp
    also have "... = int n * port_move p"
      by (rule sum_replicated_port)
    also have "... = run_shift r"
      using Pair by (simp add: mult.commute)
    finally show ?thesis .
  qed
qed

lemma expand_word_length:
  "length (expand_word w) = word_ticks w"
  by (induct w; simp_all add: expand_word_def word_ticks_def)

lemma expand_word_shift:
  "sum_list (map port_move (expand_word w)) = word_shift w"
  by (induct w;
      simp_all add: expand_word_def word_shift_def sum_list_append)

fun literal_replay ::
  "ah_port list \<Rightarrow> ah_configuration \<Rightarrow> ah_configuration option" where
  "literal_replay [] c = Some c"
| "literal_replay (p#ps) c =
    (if ah_halted c \<or> observed_port c \<noteq> p then None
     else literal_replay ps (ah_step c))"

lemma literal_replay_head:
  assumes "literal_replay ps c = Some c'"
  shows "ah_head c' = ah_head c + sum_list (map port_move ps)"
  using assms
proof (induct ps arbitrary: c)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  from Cons.prems have live: "\<not> ah_halted c"
    and port: "observed_port c = p"
    and tail: "literal_replay ps (ah_step c) = Some c'"
    by (auto split: if_splits)
  have "ah_head c' = ah_head (ah_step c) +
      sum_list (map port_move ps)"
    using Cons.hyps[OF tail] .
  also have "... = ah_head c + port_move p +
      sum_list (map port_move ps)"
    using literal_table_has_port_move[OF live] port by simp
  finally show ?case by simp
qed

lemma literal_replay_directional_clock:
  assumes replay: "literal_replay ps c = Some c'"
    and no_halt_port: "PF0 \<notin> set ps"
  shows "ah_left c' = ah_left c + sum_list (map port_left ps) \<and>
    ah_right c' = ah_right c + sum_list (map port_right ps)"
  using replay no_halt_port
proof (induct ps arbitrary: c)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  from Cons.prems(1) have live: "\<not> ah_halted c"
    and port: "observed_port c = p"
    and tail: "literal_replay ps (ah_step c) = Some c'"
    by (auto split: if_splits)
  have pne: "p \<noteq> PF0" and tail_no_halt: "PF0 \<notin> set ps"
    using Cons.prems(2) by auto
  have left_step: "ah_left (ah_step c) = ah_left c + port_left p"
    and right_step: "ah_right (ah_step c) = ah_right c + port_right p"
    using literal_table_has_directional_clock[OF live] port pne
    by auto
  have tail_clock:
      "ah_left c' = ah_left (ah_step c) + sum_list (map port_left ps) \<and>
       ah_right c' = ah_right (ah_step c) + sum_list (map port_right ps)"
    using Cons.hyps[OF tail tail_no_halt] .
  show ?case using tail_clock left_step right_step by simp
qed

lemma one_nonhalt_port_direction:
  assumes "p \<noteq> PF0"
  shows "port_left p + port_right p = 1"
  using assms by (cases p; simp add: port_left_def port_right_def)

lemma nonhalt_port_direction_count:
  assumes "PF0 \<notin> set ps"
  shows "sum_list (map port_left ps) + sum_list (map port_right ps) = length ps"
  using assms
  by (induct ps) (auto simp: one_nonhalt_port_direction algebra_simps)

theorem admitted_literal_macro_has_length_and_shift:
  assumes admitted: "literal_replay (expand_word w) c = Some c'"
  shows "length (expand_word w) = word_ticks w"
    "ah_head c' = ah_head c + word_shift w"
  using expand_word_length expand_word_shift literal_replay_head[OF admitted]
  by simp_all

theorem admitted_literal_macro_has_physical_clock:
  assumes admitted: "literal_replay (expand_word w) c = Some c'"
  shows "ah_left c' = ah_left c +
      sum_list (map port_left (expand_word w))"
    "ah_right c' = ah_right c +
      sum_list (map port_right (expand_word w))"
    "(ah_left c' - ah_left c) + (ah_right c' - ah_right c) =
      word_ticks w"
proof -
  have left: "ah_left c' = ah_left c +
      sum_list (map port_left (expand_word w))"
    and right: "ah_right c' = ah_right c +
      sum_list (map port_right (expand_word w))"
    using literal_replay_directional_clock[OF admitted expand_word_has_no_halt_port]
    by auto
  then show "ah_left c' = ah_left c +
      sum_list (map port_left (expand_word w))"
    "ah_right c' = ah_right c +
      sum_list (map port_right (expand_word w))" by simp_all
  show "(ah_left c' - ah_left c) + (ah_right c' - ah_right c) =
      word_ticks w"
    using left right nonhalt_port_direction_count[OF expand_word_has_no_halt_port[of w]]
      expand_word_length[of w]
    by simp
qed

lemma literal_port_direction_difference:
  "sum_list (map port_move ps) =
    int (sum_list (map port_right ps)) - int (sum_list (map port_left ps))"
proof (induction ps)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  then show ?case by (cases p) (simp_all add: port_right_def port_left_def algebra_simps)
qed

theorem literal_admitted_directional_outputs:
  assumes replay: "literal_replay (expand_word w) c = Some d"
  shows "2 * int (ah_left d - ah_left c) = int (word_ticks w) - word_shift w"
    "2 * int (ah_right d - ah_right c) = int (word_ticks w) + word_shift w"
proof -
  let ?p = "expand_word w"
  let ?L = "sum_list (map port_left ?p)"
  let ?R = "sum_list (map port_right ?p)"
  have "word_ticks w = ?L + ?R"
    using nonhalt_port_direction_count[OF expand_word_has_no_halt_port[of w]]
      expand_word_length[of w] by simp
  then have total: "int (word_ticks w) = int ?L + int ?R" by simp
  have displacement: "word_shift w = int ?R - int ?L"
    using literal_port_direction_difference[of ?p] expand_word_shift[of w] by simp
  have clocks: "ah_left d - ah_left c = ?L" "ah_right d - ah_right c = ?R"
    using admitted_literal_macro_has_physical_clock[OF replay] by simp_all
  show "2 * int (ah_left d - ah_left c) = int (word_ticks w) - word_shift w"
    "2 * int (ah_right d - ah_right c) = int (word_ticks w) + word_shift w"
    unfolding clocks using total displacement by linarith+
qed
ML \<open>
  val checked = @{thms literal_port_direction_difference literal_admitted_directional_outputs};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Antihydra directional clock proof depends on an untrusted proof";
\<close>

definition literal_terminal_admitted ::
  "port_word \<Rightarrow> ah_configuration \<Rightarrow> ah_configuration \<Rightarrow> bool"
where
  "literal_terminal_admitted w c c' \<longleftrightarrow>
    literal_replay (expand_word w) c = Some c' \<and>
    observed_port c' = PF0 \<and> \<not> ah_halted c'"

lemma terminal_admission_reaches_exact_halt:
  assumes "literal_terminal_admitted w c c'"
  shows "ah_halted (ah_step c')"
    "ah_head (ah_step c') = ah_head c'"
  using assms observed_port_components[of c']
  by (simp_all add: literal_terminal_admitted_def halt_boundary_does_not_move_or_write)

lemma right_mark_run_admitted:
  assumes qp: "(q,p) = (StateA,PA1) \<or> (q,p) = (StateE,PE1)"
    and control: "ah_control c = q"
    and live: "\<not> ah_halted c"
    and cells: "\<And>i. i<n \<Longrightarrow> ah_head c + int i \<in> ah_ones c"
  shows "\<exists>c'. literal_replay (replicate n p) c = Some c' \<and>
    ah_control c' = q \<and> ah_ones c' = ah_ones c \<and>
    ah_head c' = ah_head c + int n \<and> \<not> ah_halted c'"
  using control live cells
proof (induct n arbitrary: c)
  case 0
  then show ?case by auto
next
  case (Suc n)
  have marked: "ah_read c = Mark"
    using Suc.prems(3)[of 0] by (simp add: ah_read_def)
  have cell: "ah_head c \<in> ah_ones c"
    using marked by (auto simp: ah_read_def split: if_splits)
  have obs: "observed_port c = p"
    using qp Suc.prems(1) marked
    by (elim disjE; simp add: observed_port.simps)
  have core: "ah_control (ah_step c) = q \<and>
      ah_ones (ah_step c) = ah_ones c \<and>
      ah_head (ah_step c) = ah_head c + 1 \<and>
      \<not> ah_halted (ah_step c)"
    using qp Suc.prems(1,2) marked cell
    by (auto simp: ah_step_def ah_write_def)
  then have step_control: "ah_control (ah_step c) = q"
    and step_tape: "ah_ones (ah_step c) = ah_ones c"
    and step_head: "ah_head (ah_step c) = ah_head c + 1"
    and step_live: "\<not> ah_halted (ah_step c)"
    by auto
  have rest: "\<And>i. i<n \<Longrightarrow>
      ah_head (ah_step c) + int i \<in> ah_ones (ah_step c)"
  proof -
    fix i assume "i<n"
    then have "Suc i < Suc n" by simp
    then have "ah_head c + int (Suc i) \<in> ah_ones c"
      by (rule Suc.prems(3))
    then show "ah_head (ah_step c) + int i \<in> ah_ones (ah_step c)"
      using step_head step_tape by (simp add: algebra_simps)
  qed
  obtain c' where tail:
      "literal_replay (replicate n p) (ah_step c) = Some c'"
    and ccontrol: "ah_control c' = q" and ctape: "ah_ones c' = ah_ones (ah_step c)"
    and chead: "ah_head c' = ah_head (ah_step c) + int n"
    and clive: "\<not> ah_halted c'"
    using Suc.hyps[OF step_control step_live rest] by blast
  have replay: "literal_replay (replicate (Suc n) p) c = Some c'"
    using Suc.prems(2) obs tail by simp
  show ?case
    using replay ccontrol ctape chead clive step_tape step_head
    by (intro exI[of _ c']) (simp add: algebra_simps)
qed

lemma left_C1_mark_run_admitted:
  assumes control: "ah_control c = StateC"
    and live: "\<not> ah_halted c"
    and cells: "\<And>i. i<n \<Longrightarrow> ah_head c - int i \<in> ah_ones c"
  shows "\<exists>c'. literal_replay (replicate n PC1) c = Some c' \<and>
    ah_control c' = StateC \<and> ah_ones c' = ah_ones c \<and>
    ah_head c' = ah_head c - int n \<and> \<not> ah_halted c'"
  using control live cells
proof (induct n arbitrary: c)
  case 0
  then show ?case by auto
next
  case (Suc n)
  have marked: "ah_read c = Mark"
    using Suc.prems(3)[of 0] by (simp add: ah_read_def)
  have cell: "ah_head c \<in> ah_ones c"
    using marked by (auto simp: ah_read_def split: if_splits)
  have obs: "observed_port c = PC1"
    using Suc.prems(1) marked by simp
  have step_control: "ah_control (ah_step c) = StateC"
    and step_tape: "ah_ones (ah_step c) = ah_ones c"
    and step_head: "ah_head (ah_step c) = ah_head c - 1"
    and step_live: "\<not> ah_halted (ah_step c)"
    using Suc.prems(1,2) marked cell
    by (simp_all add: ah_step_def ah_write_def insert_absorb)
  have rest: "\<And>i. i<n \<Longrightarrow>
      ah_head (ah_step c) - int i \<in> ah_ones (ah_step c)"
  proof -
    fix i assume "i<n"
    then have "Suc i < Suc n" by simp
    then have next_cell: "ah_head c - int (Suc i) \<in> ah_ones c"
      by (rule Suc.prems(3))
    have shift_eq: "ah_head (ah_step c) - int i =
        ah_head c - int (Suc i)"
      using step_head by arith
    show "ah_head (ah_step c) - int i \<in> ah_ones (ah_step c)"
      using next_cell by (simp only: step_tape shift_eq)
  qed
  obtain c' where tail:
      "literal_replay (replicate n PC1) (ah_step c) = Some c'"
    and ccontrol: "ah_control c' = StateC"
    and ctape: "ah_ones c' = ah_ones (ah_step c)"
    and chead: "ah_head c' = ah_head (ah_step c) - int n"
    and clive: "\<not> ah_halted c'"
    using Suc.hyps[OF step_control step_live rest] by blast
  have replay: "literal_replay (replicate (Suc n) PC1) c = Some c'"
    using Suc.prems(2) obs tail by simp
  show ?case
    using replay ccontrol ctape chead clive step_tape step_head
    by (intro exI[of _ c']) (simp add: algebra_simps)
qed

definition ah_section :: "int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ah_configuration \<Rightarrow> bool" where
  "ah_section s a b c \<longleftrightarrow>
    ah_control c = StateE \<and> \<not> ah_halted c \<and>
    ah_head c = s + int b + 1 \<and>
    ah_ones c = {i. s - int a \<le> i \<and> i < s} \<union>
      {i. s < i \<and> i \<le> s + int b}"

lemma startup_section_invariant:
  "ah_section (-4) 0 4 ah_startup_section"
  by (auto simp: ah_section_def ah_startup_section_def; presburger)

lemma section_entry_ports:
  assumes "ah_section s a b c" "0 < b"
  shows "observed_port c = PE0"
    "observed_port (ah_step c) = PF1"
    "\<not> ah_halted (ah_step c)"
    "ah_head (ah_step (ah_step c)) = s + int b + 1"
    "ah_control (ah_step (ah_step c)) = StateA"
    "\<not> ah_halted (ah_step (ah_step c))"
  using assms
  by (auto simp: ah_section_def ah_read_def ah_step_def ah_write_def;
      presburger)+


definition ah_sweep_shape ::
  "int \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> ah_configuration \<Rightarrow> bool" where
  "ah_sweep_shape s a m j c \<longleftrightarrow>
    ah_control c = StateE \<and> \<not> ah_halted c \<and>
    ah_head c = m + 1 \<and> s + 1 \<le> m \<and>
    ah_ones c = {i. s - int a \<le> i \<and> i < s} \<union>
      {i. s < i \<and> i \<le> m} \<union>
      {i. m + 2 \<le> i \<and> i \<le> m + int (3*j) + 1}"

lemma section_initial_sweep:
  assumes sec: "ah_section s a b c" and positive: "0 < b"
  shows "ah_sweep_shape s a (s + int b) 0 c"
proof -
  have bound: "s + 1 \<le> s + int b" using positive by simp
  have empty: "{i::int. s + int b + 2 \<le> i \<and> i \<le> s + int b + 1} = {}"
    by auto
  show ?thesis
    using sec bound by (simp add: ah_sweep_shape_def ah_section_def empty)
qed


lemma section_marks_left_of_head:
  assumes sec: "ah_section s a b c" and mark: "i \<in> ah_ones c"
  shows "i < ah_head c"
proof -
  have head: "ah_head c = s + int b + 1" using sec by (simp add: ah_section_def)
  have bounds: "i < s \<or> i \<le> s + int b"
    using sec mark by (auto simp: ah_section_def)
  have nonnegative: "0 \<le> int b" by simp
  show ?thesis using head bounds nonnegative by linarith
qed


lemma section_observes_E0:
  assumes sec: "ah_section s a b c"
  shows "observed_port c = PE0"
proof -
  have control: "ah_control c = StateE" using sec by (simp add: ah_section_def)
  have blank: "ah_head c \<notin> ah_ones c"
    using section_marks_left_of_head[OF sec] by auto
  show ?thesis using control blank by (simp add: ah_read_def)
qed

lemma non_E0_port_is_not_section:
  assumes "observed_port c \<noteq> PE0"
  shows "\<not> ah_section s a b c"
  using assms section_observes_E0 by blast

lemma intermediate_sweep_is_not_section:
  assumes shape: "ah_sweep_shape s a m j c" and progressed: "0 < j"
  shows "\<not> ah_section s' a' b' c"
proof
  assume sec: "ah_section s' a' b' c"
  have positive: "1 \<le> int (3*j)" using progressed by simp
  have mark: "m+2 \<in> ah_ones c"
    using shape positive by (auto simp: ah_sweep_shape_def)
  have head: "ah_head c = m+1" using shape by (simp add: ah_sweep_shape_def)
  have "m+2 < ah_head c" using section_marks_left_of_head[OF sec mark] .
  then show False using head by simp
qed

lemma literal_east_turn:
  assumes live: "\<not> ah_halted c"
    and control: "ah_control c = StateE"
    and blank: "ah_head c \<notin> ah_ones c"
    and left: "ah_head c - 1 \<in> ah_ones c"
  defines "d \<equiv> ah_step (ah_step c)"
  shows "literal_replay [PE0,PF1] c = Some d"
    "ah_control d = StateA"
    "\<not> ah_halted d"
    "ah_head d = ah_head c"
    "ah_ones d = insert (ah_head c) (ah_ones c - {ah_head c-1})"
  using live control blank left
  by (simp add: d_def ah_step_def ah_read_def ah_write_def algebra_simps; auto)+



lemma literal_north_turn:
  assumes live: "\<not> ah_halted c"
    and control: "ah_control c = StateA"
    and blank: "ah_head c \<notin> ah_ones c"
    and next_blank: "ah_head c + 1 \<notin> ah_ones c"
  defines "d \<equiv> ah_step (ah_step c)"
  shows "literal_replay [PA0,PB0] c = Some d"
    "ah_control d = StateC"
    "\<not> ah_halted d"
    "ah_head d = ah_head c"
    "ah_ones d = insert (ah_head c) (ah_ones c)"
  using live control blank next_blank
  by (simp add: d_def ah_step_def ah_read_def ah_write_def algebra_simps; auto)+

lemma literal_west_turn:
  assumes live: "\<not> ah_halted c" and control: "ah_control c = StateC"
    and blank: "ah_head c \<notin> ah_ones c"
    and m1: "ah_head c - 1 \<in> ah_ones c"
  defines "d \<equiv> ah_step (ah_step c)"
  shows "literal_replay [PC0,PD1] c = Some d"
    "ah_control d = StateB"
    "\<not> ah_halted d"
    "ah_head d = ah_head c - 2"
    "ah_ones d = insert (ah_head c) (ah_ones c) - {ah_head c-1}"
  using live control blank m1
  by (simp add: d_def ah_step_def ah_read_def ah_write_def algebra_simps;
      auto)+

definition ah_sweep_west_shape ::
  "int \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> ah_configuration \<Rightarrow> bool" where
  "ah_sweep_west_shape s a m j c \<longleftrightarrow>
    ah_control c = StateB \<and> \<not> ah_halted c \<and>
    ah_head c = m - 2 \<and> s + 2 \<le> m \<and>
    ah_ones c = {i. s - int a \<le> i \<and> i < s} \<union>
      {i. s < i \<and> i \<le> m - 2} \<union>
      {i. m \<le> i \<and> i \<le> m + int (3*j) + 2}"

lemma literal_replay_append:
  "literal_replay (ps @ qs) c =
    (case literal_replay ps c of None \<Rightarrow> None
       | Some d \<Rightarrow> literal_replay qs d)"
  by (induct ps arbitrary: c) (auto split: if_splits option.splits)

lemma sweep_east_mark_run:
  assumes shape: "ah_sweep_shape s a m j c"
  shows "\<exists>d. literal_replay
      ([PE0,PF1] @ replicate (3*j+1) PA1) c = Some d \<and>
    ah_control d = StateA \<and> \<not> ah_halted d \<and>
    ah_head d = m + int (3*j) + 2 \<and>
    ah_ones d = insert (m+1) (ah_ones c - {m})"
proof -
  have live: "\<not> ah_halted c" and control: "ah_control c = StateE"
    and head: "ah_head c = m+1" and bound: "s+1 \<le> m"
    using shape by (auto simp: ah_sweep_shape_def)
  have tape: "ah_ones c = {i. s - int a \<le> i \<and> i < s} \<union>
      {i. s < i \<and> i \<le> m} \<union>
      {i. m + 2 \<le> i \<and> i \<le> m + int (3*j) + 1}"
    using shape by (simp add: ah_sweep_shape_def)
  have blank: "ah_head c \<notin> ah_ones c"
    using tape head bound by auto
  have marked: "ah_head c - 1 \<in> ah_ones c"
    using tape head bound by auto
  let ?d = "ah_step (ah_step c)"
  have turn:
      "literal_replay [PE0,PF1] c = Some ?d"
      "ah_control ?d = StateA" "\<not> ah_halted ?d"
      "ah_head ?d = m+1"
      "ah_ones ?d = insert (m+1) (ah_ones c - {m})"
    using literal_east_turn[OF live control blank marked] head
    by simp_all
  have marks: "ah_head ?d + int i \<in> ah_ones ?d" if "i < 3*j+1" for i
  proof (cases i)
    case 0
    then show ?thesis using turn(4,5) by simp
  next
    case (Suc k)
    have lower: "m+2 \<le> m+1+int i" using Suc by simp
    have upper: "m+1+int i \<le> m + int (3*j) + 1"
      using that by simp
    have member: "m+1+int i \<in> ah_ones c"
      using tape lower upper by simp
    have distinct: "m+1+int i \<noteq> m" using Suc by simp
    show ?thesis using turn(4,5) member distinct by simp
  qed
  have qp: "(StateA, PA1) = (StateA, PA1) \<or>
      (StateA, PA1) = (StateE, PE1)" by simp
  obtain d where result:
      "literal_replay (replicate (3*j+1) PA1) ?d = Some d"
      "ah_control d = StateA" "\<not> ah_halted d"
      "ah_head d = ah_head ?d + int (3*j+1)"
      "ah_ones d = ah_ones ?d"
    using right_mark_run_admitted[OF qp turn(2) turn(3) marks] by blast
  have replay: "literal_replay ([PE0,PF1] @ replicate (3*j+1) PA1) c = Some d"
    by (simp only: literal_replay_append turn(1) option.simps result(1))
  show ?thesis using replay result turn by (intro exI[of _ d]) (simp add: algebra_simps)
qed

lemma sweep_to_west_turn:
  assumes shape: "ah_sweep_shape s a m j c" and room: "s+2 \<le> m"
  shows "\<exists>c'. literal_replay
    ([PE0,PF1] @ replicate (3*j+1) PA1 @ [PA0,PB0] @
      replicate (3*j+2) PC1 @ [PC0,PD1]) c = Some c' \<and>
    ah_sweep_west_shape s a m j c'"
proof -
  let ?q = "m + int (3*j) + 2"
  obtain d where east:
      "literal_replay ([PE0,PF1] @ replicate (3*j+1) PA1) c = Some d"
      "ah_control d = StateA" "\<not> ah_halted d"
      "ah_head d = ?q"
      "ah_ones d = insert (m+1) (ah_ones c - {m})"
    using sweep_east_mark_run[OF shape] by blast
  have tape: "ah_ones c = {i. s - int a \<le> i \<and> i < s} \<union>
      {i. s < i \<and> i \<le> m} \<union>
      {i. m + 2 \<le> i \<and> i \<le> m + int (3*j) + 1}"
    using shape by (simp add: ah_sweep_shape_def)
  have nonnegative: "0 \<le> int (3*j)" by simp
  have blank: "ah_head d \<notin> ah_ones d"
    using east(4,5) tape room nonnegative by (auto; linarith)
  have next_blank: "ah_head d+1 \<notin> ah_ones d"
    using east(4,5) tape room nonnegative by (auto; linarith)
  let ?e = "ah_step (ah_step d)"
  have north:
      "literal_replay [PA0,PB0] d = Some ?e"
      "ah_control ?e = StateC" "\<not> ah_halted ?e"
      "ah_head ?e = ?q"
      "ah_ones ?e = insert ?q (ah_ones d)"
    using literal_north_turn[OF east(3) east(2) blank next_blank] east(4)
    by simp_all
  have marks: "ah_head ?e - int i \<in> ah_ones ?e" if "i < 3*j+2" for i
  proof (cases i)
    case 0
    then show ?thesis using north(4,5) by simp
  next
    case (Suc k)
    have lower: "m+1 \<le> ?q - int i" using that by simp
    have upper: "?q - int i \<le> m+int(3*j)+1" using Suc by simp
    have "?q - int i \<in> ah_ones d"
      using east(5) tape lower upper by auto
    then show ?thesis using north(4,5) by simp
  qed
  obtain f where west:
      "literal_replay (replicate (3*j+2) PC1) ?e = Some f"
      "ah_control f = StateC" "\<not> ah_halted f"
      "ah_head f = ah_head ?e - int (3*j+2)"
      "ah_ones f = ah_ones ?e"
    using left_C1_mark_run_admitted[OF north(2) north(3) marks] by blast
  have head: "ah_head f = m" using west(4) north(4) by simp
  have ftape: "ah_ones f = insert ?q (insert (m+1) (ah_ones c - {m}))"
    using west(5) north(5) east(5) by simp
  have fblank: "ah_head f \<notin> ah_ones f"
    using ftape head nonnegative by simp
  have fm1: "ah_head f - 1 \<in> ah_ones f"
    using ftape head tape room by simp
  let ?g = "ah_step (ah_step f)"
  have ending:
      "literal_replay [PC0,PD1] f = Some ?g"
      "ah_control ?g = StateB" "\<not> ah_halted ?g"
      "ah_head ?g = m-2"
      "ah_ones ?g = insert m (ah_ones f) - {m-1}"
    using literal_west_turn[OF west(3) west(2) fblank fm1] head
    by simp_all
  have merged:
      "insert m (insert ?q (insert (m+1) (ah_ones c - {m}))) - {m-1} =
        {i. s - int a \<le> i \<and> i < s} \<union>
        {i. s < i \<and> i \<le> m-2} \<union>
        {i. m \<le> i \<and> i \<le> m + int (3*j) + 2}"
    unfolding tape
  proof (rule set_eqI)
    fix x
    consider (below) "x < m-1" | (removed) "x = m-1" | (center) "x = m" |
      (first) "x = m+1" | (above) "m+2 \<le> x" by linarith
    then show "x \<in> insert m (insert ?q (insert (m+1)
        (({i. s - int a \<le> i \<and> i < s} \<union>
          {i. s < i \<and> i \<le> m} \<union>
          {i. m + 2 \<le> i \<and> i \<le> m + int (3*j) + 1}) - {m}))) - {m-1} \<longleftrightarrow>
        x \<in> {i. s - int a \<le> i \<and> i < s} \<union>
          {i. s < i \<and> i \<le> m-2} \<union>
          {i. m \<le> i \<and> i \<le> m + int (3*j) + 2}"
      using room nonnegative
      by cases (auto simp only: insert_iff Diff_iff Un_iff singleton_iff mem_Collect_eq;
          linarith)+
  qed
  have new_shape: "ah_sweep_west_shape s a m j ?g"
    using ending(2,3,4,5) ftape room merged
    by (simp add: ah_sweep_west_shape_def)
  let ?p = "[PE0,PF1] @ replicate (3*j+1) PA1"
  have p1: "literal_replay (?p @ [PA0,PB0]) c = Some ?e"
    by (subst literal_replay_append, subst east(1), simp only: option.simps north(1))
  have p2: "literal_replay ((?p @ [PA0,PB0]) @ replicate (3*j+2) PC1) c = Some f"
    by (subst literal_replay_append, subst p1, simp only: option.simps west(1))
  have p3: "literal_replay (((?p @ [PA0,PB0]) @ replicate (3*j+2) PC1) @
      [PC0,PD1]) c = Some ?g"
    by (subst literal_replay_append, subst p2, simp only: option.simps ending(1))
  have replay: "literal_replay
    ([PE0,PF1] @ replicate (3*j+1) PA1 @ [PA0,PB0] @
      replicate (3*j+2) PC1 @ [PC0,PD1]) c = Some ?g"
    using p3 by (simp only: append.assoc)
  show ?thesis using replay new_shape by blast
qed

lemma literal_sweep_return:
  assumes live: "\<not> ah_halted c" and control: "ah_control c = StateB"
    and here: "ah_head c \<in> ah_ones c"
    and left: "ah_head c - 1 \<in> ah_ones c"
  defines "d \<equiv> ah_step (ah_step (ah_step c))"
  shows "literal_replay [PB1,PE1,PE1] c = Some d"
    "ah_control d = StateE"
    "\<not> ah_halted d"
    "ah_head d = ah_head c + 1"
    "ah_ones d = ah_ones c"
  using live control here left
  by (simp add: d_def ah_step_def ah_read_def ah_write_def algebra_simps;
      auto)+

lemma west_shape_finishes_sweep:
  assumes shape: "ah_sweep_west_shape s a m j c" and room: "s+4 \<le> m"
  shows "\<exists>d. literal_replay [PB1,PE1,PE1] c = Some d \<and>
    ah_sweep_shape s a (m-2) (Suc j) d"
proof -
  have control: "ah_control c = StateB" and live: "\<not> ah_halted c"
    and head: "ah_head c = m-2"
    and tape: "ah_ones c = {i. s - int a \<le> i \<and> i < s} \<union>
      {i. s < i \<and> i \<le> m-2} \<union>
      {i. m \<le> i \<and> i \<le> m + int (3*j) + 2}"
    using shape by (auto simp: ah_sweep_west_shape_def)
  have here: "ah_head c \<in> ah_ones c" using head tape room by (auto; linarith)
  have left: "ah_head c - 1 \<in> ah_ones c" using head tape room by (auto; linarith)
  let ?d = "ah_step (ah_step (ah_step c))"
  have result:
      "literal_replay [PB1,PE1,PE1] c = Some ?d"
      "ah_control ?d = StateE" "\<not> ah_halted ?d"
      "ah_head ?d = m-1" "ah_ones ?d = ah_ones c"
    using literal_sweep_return[OF live control here left] head by simp_all
  have next_shape: "ah_sweep_shape s a (m-2) (Suc j) ?d"
    using result(2,3,4,5) tape room
    by (simp add: ah_sweep_shape_def algebra_simps)
  show ?thesis using result(1) next_shape by blast
qed

lemma literal_sweep_word_admitted:
  assumes shape: "ah_sweep_shape s a m j c" and room: "s+4 \<le> m"
  shows "\<exists>d. literal_replay (expand_word (sweep_word j)) c = Some d \<and>
    ah_sweep_shape s a (m-2) (Suc j) d"
proof -
  let ?prefix = "[PE0,PF1] @ replicate (3*j+1) PA1 @ [PA0,PB0] @
    replicate (3*j+2) PC1 @ [PC0,PD1]"
  have room2: "s+2 \<le> m" using room by linarith
  obtain c' where prefix:
    "literal_replay ?prefix c = Some c'" "ah_sweep_west_shape s a m j c'"
    using sweep_to_west_turn[OF shape room2] by blast
  obtain d where suffix:
    "literal_replay [PB1,PE1,PE1] c' = Some d"
    "ah_sweep_shape s a (m-2) (Suc j) d"
    using west_shape_finishes_sweep[OF prefix(2) room] by blast
  have replay: "literal_replay (?prefix @ [PB1,PE1,PE1]) c = Some d"
    by (subst literal_replay_append, subst prefix(1), simp only: option.simps suffix(1))
  have word: "expand_word (sweep_word j) = ?prefix @ [PB1,PE1,PE1]"
    by (simp add: expand_word_def sweep_word_def numeral_2_eq_2)
  have actual: "literal_replay (expand_word (sweep_word j)) c = Some d"
    by (subst word, rule replay)
  show ?thesis
    by (rule exI[of _ d], rule conjI, rule actual, rule suffix(2))
qed

lemma expand_word_append [simp]:
  "expand_word (u@v) = expand_word u @ expand_word v"
  by (simp add: expand_word_def concat_append)

theorem literal_sweep_prefix_admitted:
  assumes sec: "ah_section s a b c" and limits: "2*n+2 \<le> b"
  shows "\<exists>d. literal_replay (expand_word (sweep_prefix n)) c = Some d \<and>
    ah_sweep_shape s a (s + int b - int (2*n)) n d"
  using limits
proof (induct n)
  case 0
  then show ?case using section_initial_sweep[OF sec] by (auto simp: expand_word_def)
next
  case (Suc n)
  have previous: "2*n+2 \<le> b" using Suc.prems by simp
  obtain d where prefix:
      "literal_replay (expand_word (sweep_prefix n)) c = Some d"
      "ah_sweep_shape s a (s+int b-int (2*n)) n d"
    using Suc.hyps[OF previous] by blast
  have integer_limit: "int (2*(Suc n)+2) \<le> int b"
    using Suc.prems by simp
  have room: "s+4 \<le> s+int b-int (2*n)"
    using integer_limit by (simp add: algebra_simps; linarith)
  obtain e where step_result:
      "literal_replay (expand_word (sweep_word n)) d = Some e"
      "ah_sweep_shape s a ((s+int b-int (2*n))-2) (Suc n) e"
    using literal_sweep_word_admitted[OF prefix(2) room] by blast
  have joined:
      "literal_replay (expand_word (sweep_prefix n) @ expand_word (sweep_word n)) c = Some e"
    by (subst literal_replay_append, subst prefix(1), simp only: option.simps step_result(1))
  show ?case using joined step_result(2)
    by (auto simp: algebra_simps)
qed

theorem literal_sweep_prefix_and_V:
  assumes sec: "ah_section s a (2*k+e) c"
    and positive: "1 \<le> k" and parity: "e \<le> 1"
  shows "\<exists>d. literal_replay
      (expand_word (sweep_prefix (k-1)) @ expand_word (suffix_v k)) c = Some d \<and>
    ah_sweep_west_shape s a (s+2+int e) (k-1) d"
proof -
  have limit: "2*(k-1)+2 \<le> 2*k+e" using positive by simp
  obtain q where prefix:
      "literal_replay (expand_word (sweep_prefix (k-1))) c = Some q"
      "ah_sweep_shape s a (s+int (2*k+e)-int (2*(k-1))) (k-1) q"
    using literal_sweep_prefix_admitted[OF sec limit] by blast
  have position: "s+int (2*k+e)-int (2*(k-1)) = s+2+int e"
    using positive by (simp add: algebra_simps)
  have room: "s+2 \<le> s+2+int e" by simp
  obtain d where suffix:
      "literal_replay
        ([PE0,PF1] @ replicate (3*(k-1)+1) PA1 @ [PA0,PB0] @
          replicate (3*(k-1)+2) PC1 @ [PC0,PD1]) q = Some d"
      "ah_sweep_west_shape s a (s+2+int e) (k-1) d"
    using sweep_to_west_turn[OF prefix(2)[unfolded position] room] by blast
  have word: "expand_word (suffix_v k) =
      [PE0,PF1] @ replicate (3*(k-1)+1) PA1 @ [PA0,PB0] @
        replicate (3*(k-1)+2) PC1 @ [PC0,PD1]"
    using positive by (cases k) (simp_all add: expand_word_def suffix_v_def algebra_simps numeral_2_eq_2)
  have replay: "literal_replay
      (expand_word (sweep_prefix (k-1)) @ expand_word (suffix_v k)) c = Some d"
    by (subst literal_replay_append, subst prefix(1), simp only: option.simps word suffix(1))
  show ?thesis using replay suffix(2) by blast
qed

lemma literal_replay_is_physical_run:
  assumes "literal_replay ps c = Some c'"
  shows "(ah_step ^^ length ps) c = c'"
  using assms
  by (induct ps arbitrary: c)
    (auto simp del: funpow.simps(2) simp add: funpow_Suc_right
      split: if_splits)

lemma literal_replay_has_no_early_halt:
  assumes replay: "literal_replay ps c = Some c'"
    and bound: "n < length ps"
  shows "\<not> ah_halted ((ah_step ^^ n) c) \<and>
    observed_port ((ah_step ^^ n) c) = ps ! n"
  using replay bound
proof (induct ps arbitrary: c n)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  then have live: "\<not> ah_halted c" and port: "observed_port c = p"
    and tail: "literal_replay ps (ah_step c) = Some c'"
    by (auto split: if_splits)
  show ?case
  proof (cases n)
    case 0
    then show ?thesis using live port by simp
  next
    case (Suc k)
    then have "k < length ps" using Cons.prems(2) by simp
    then have "\<not> ah_halted ((ah_step ^^ k) (ah_step c)) \<and>
      observed_port ((ah_step ^^ k) (ah_step c)) = ps ! k"
      using Cons.hyps[OF tail] by simp
    then show ?thesis using Suc
      by (simp del: funpow.simps(2) add: funpow_Suc_right)
  qed
qed

corollary admitted_word_has_no_early_halt_port:
  assumes replay: "literal_replay (expand_word w) c = Some c'"
    and bound: "n < word_ticks w"
  shows "\<not> ah_halted ((ah_step ^^ n) c) \<and>
    observed_port ((ah_step ^^ n) c) \<noteq> PF0"
  using literal_replay_has_no_early_halt[OF replay, of n]
    expand_word_has_no_halt_port[of w] bound expand_word_length[of w]
  by (metis nth_mem)



lemma literal_replay_no_internal_section:
  assumes replay: "literal_replay ps c = Some c'"
    and after: "0 < n" and before: "n < length ps"
    and tail: "PE0 \<notin> set (tl ps)"
  shows "\<not> ah_section s a b ((ah_step ^^ n) c)"
proof -
  obtain k where n: "n = Suc k" using after by (cases n) auto
  have k: "k < length (tl ps)" using before n by simp
  have member: "tl ps ! k \<in> set (tl ps)" by (rule nth_mem[OF k])
  have different: "tl ps ! k \<noteq> PE0"
  proof
    assume equal: "tl ps ! k = PE0"
    have "PE0 \<in> set (tl ps)" using member by (simp only: equal)
    then show False using tail by contradiction
  qed
  have nth: "tl ps ! k = ps ! n" using n before by (cases ps) auto
  have port: "observed_port ((ah_step ^^ n) c) = ps ! n"
    using literal_replay_has_no_early_halt[OF replay before] by simp
  have observed: "observed_port ((ah_step ^^ n) c) = tl ps ! k"
    by (rule trans[OF port nth[symmetric]])
  have "observed_port ((ah_step ^^ n) c) \<noteq> PE0"
    by (subst observed, rule different)
  then show ?thesis by (rule non_E0_port_is_not_section)
qed

lemma sweep_word_has_no_later_E0:
  "PE0 \<notin> set (tl (expand_word (sweep_word j)))"
  by (simp add: expand_word_def sweep_word_def)

lemma suffix_v_has_no_later_E0:
  "PE0 \<notin> set (tl (expand_word (suffix_v k)))"
  by (simp add: expand_word_def suffix_v_def)

lemma admitted_sweep_has_no_internal_section:
  assumes "literal_replay (expand_word (sweep_word j)) c = Some c'"
    "0 < n" "n < word_ticks (sweep_word j)"
  shows "\<not> ah_section s a b ((ah_step ^^ n) c)"
  by (rule literal_replay_no_internal_section[OF assms(1,2)])
    (use assms(3) expand_word_length sweep_word_has_no_later_E0 in auto)

lemma admitted_suffix_v_has_no_internal_section:
  assumes "literal_replay (expand_word (suffix_v k)) c = Some c'"
    "0 < n" "n < word_ticks (suffix_v k)"
  shows "\<not> ah_section s a b ((ah_step ^^ n) c)"
  by (rule literal_replay_no_internal_section[OF assms(1,2)])
    (use assms(3) expand_word_length suffix_v_has_no_later_E0 in auto)

lemma literal_replay_append_no_internal_section:
  assumes first: "literal_replay xs c = Some d"
    and second: "literal_replay ys d = Some f"
    and first_internal: "\<And>t s a b. 0<t \<Longrightarrow> t<length xs \<Longrightarrow>
      \<not> ah_section s a b ((ah_step ^^ t) c)"
    and second_internal: "\<And>t s a b. 0<t \<Longrightarrow> t<length ys \<Longrightarrow>
      \<not> ah_section s a b ((ah_step ^^ t) d)"
    and boundary: "\<And>s a b. 0 < length xs \<Longrightarrow> \<not> ah_section s a b d"
    and t: "0 < t" "t < length (xs@ys)"
  shows "\<not> ah_section s a b ((ah_step ^^ t) c)"
proof (cases "t < length xs")
  case True
  then show ?thesis using first_internal t by blast
next
  case False
  have dle: "length xs \<le> t" using False by simp
  have physical: "(ah_step ^^ length xs) c = d"
    by (rule literal_replay_is_physical_run[OF first])
  show ?thesis
  proof (cases "t = length xs")
    case True
    then show ?thesis using boundary t physical by simp
  next
    case False
    let ?u = "t - length xs"
    have u0: "0 < ?u" using dle False by simp
    have ulen: "?u < length ys" using t dle by simp
    have split: "t = ?u + length xs" using dle by simp
    have run: "(ah_step ^^ t) c = (ah_step ^^ ?u) d"
      by (subst split, simp only: funpow_add comp_apply physical)
    show ?thesis using second_internal[OF u0 ulen] run by simp
  qed
qed

theorem literal_sweep_prefix_has_no_internal_section:
  assumes sec: "ah_section s a b c" and limit: "2*n+2 \<le> b"
    and after: "0<t" and before: "t < length (expand_word (sweep_prefix n))"
  shows "\<not> ah_section s' a' b' ((ah_step ^^ t) c)"
  using limit after before
proof (induct n arbitrary: t s' a' b')
  case 0
  then show ?case by (simp add: expand_word_def)
next
  case (Suc n)
  have previous: "2*n+2 \<le> b" using Suc.prems(1) by simp
  obtain d where first:
      "literal_replay (expand_word (sweep_prefix n)) c = Some d"
      "ah_sweep_shape s a (s+int b-int(2*n)) n d"
    using literal_sweep_prefix_admitted[OF sec previous] by blast
  have integer_limit: "int (2*(Suc n)+2) \<le> int b"
    using Suc.prems(1) by simp
  have room: "s+4 \<le> s+int b-int (2*n)"
    using integer_limit by (simp add: algebra_simps; linarith)
  obtain f where second:
      "literal_replay (expand_word (sweep_word n)) d = Some f"
      "ah_sweep_shape s a ((s+int b-int(2*n))-2) (Suc n) f"
    using literal_sweep_word_admitted[OF first(2) room] by blast
  have first_internal:
    "\<And>u x y z. 0<u \<Longrightarrow> u<length (expand_word (sweep_prefix n)) \<Longrightarrow>
      \<not> ah_section x y z ((ah_step ^^ u) c)"
  proof -
    fix u x y z assume u0: "0<u" and ul: "u<length (expand_word (sweep_prefix n))"
    show "\<not> ah_section x y z ((ah_step ^^ u) c)"
      by (rule Suc.hyps[OF previous u0 ul])
  qed
  have second_internal:
    "\<And>u x y z. 0<u \<Longrightarrow> u<length (expand_word (sweep_word n)) \<Longrightarrow>
      \<not> ah_section x y z ((ah_step ^^ u) d)"
  proof -
    fix u x y z assume u0: "0<u" and ul: "u<length (expand_word (sweep_word n))"
    have bound: "u < word_ticks (sweep_word n)" using ul expand_word_length by simp
    show "\<not> ah_section x y z ((ah_step ^^ u) d)"
      by (rule admitted_sweep_has_no_internal_section[OF second(1) u0 bound])
  qed
  have boundary: "\<And>x y z. 0 < length (expand_word (sweep_prefix n)) \<Longrightarrow>
    \<not> ah_section x y z d"
  proof -
    fix x y z assume nonempty: "0 < length (expand_word (sweep_prefix n))"
    have positive: "0 < n" using nonempty by (cases n) (auto simp: expand_word_def)
    show "\<not> ah_section x y z d"
      by (rule intermediate_sweep_is_not_section[OF first(2) positive])
  qed
  have before: "t < length (expand_word (sweep_prefix n) @ expand_word (sweep_word n))"
    using Suc.prems(3) by simp
  show ?case
    by (rule literal_replay_append_no_internal_section[OF first(1) second(1)
        first_internal second_internal boundary Suc.prems(2) before])
qed

theorem literal_sweep_prefix_and_V_no_internal_section:
  assumes sec: "ah_section s a (2*k+e) c" and positive: "1 \<le> k" and parity: "e \<le> 1"
    and after: "0<t"
    and before: "t < length (expand_word (sweep_prefix (k-1)) @ expand_word (suffix_v k))"
  shows "\<not> ah_section s' a' b' ((ah_step ^^ t) c)"
proof -
  have limit: "2*(k-1)+2 \<le> 2*k+e" using positive by simp
  obtain q where prefix:
      "literal_replay (expand_word (sweep_prefix (k-1))) c = Some q"
      "ah_sweep_shape s a (s+int (2*k+e)-int (2*(k-1))) (k-1) q"
    using literal_sweep_prefix_admitted[OF sec limit] by blast
  obtain f where total:
      "literal_replay (expand_word (sweep_prefix (k-1)) @ expand_word (suffix_v k)) c = Some f"
    using literal_sweep_prefix_and_V[OF sec positive parity] by blast
  have second: "literal_replay (expand_word (suffix_v k)) q = Some f"
    using total by (subst (asm) literal_replay_append, subst (asm) prefix(1), simp)
  have first_internal:
    "\<And>u x y z. 0<u \<Longrightarrow> u<length (expand_word (sweep_prefix (k-1))) \<Longrightarrow>
      \<not> ah_section x y z ((ah_step ^^ u) c)"
  proof -
    fix u x y z assume u0: "0<u" and ul: "u<length (expand_word (sweep_prefix (k-1)))"
    show "\<not> ah_section x y z ((ah_step ^^ u) c)"
      by (rule literal_sweep_prefix_has_no_internal_section[OF sec limit u0 ul])
  qed
  have second_internal:
    "\<And>u x y z. 0<u \<Longrightarrow> u<length (expand_word (suffix_v k)) \<Longrightarrow>
      \<not> ah_section x y z ((ah_step ^^ u) q)"
  proof -
    fix u x y z assume u0: "0<u" and ul: "u<length (expand_word (suffix_v k))"
    have bound: "u < word_ticks (suffix_v k)" using ul expand_word_length by simp
    show "\<not> ah_section x y z ((ah_step ^^ u) q)"
      by (rule admitted_suffix_v_has_no_internal_section[OF second u0 bound])
  qed
  have boundary: "\<And>x y z. 0 < length (expand_word (sweep_prefix (k-1))) \<Longrightarrow>
    \<not> ah_section x y z q"
  proof -
    fix x y z assume nonempty: "0 < length (expand_word (sweep_prefix (k-1)))"
    have count: "0 < k-1" using nonempty
      by (cases "k-1") (auto simp: expand_word_def)
    show "\<not> ah_section x y z q"
      by (rule intermediate_sweep_is_not_section[OF prefix(2) count])
  qed
  show ?thesis
    by (rule literal_replay_append_no_internal_section[OF prefix(1) second
        first_internal second_internal boundary after before])
qed

lemma terminal_admission_preserves_exact_boundary:
  assumes "literal_terminal_admitted w c c'"
  shows "ah_ones (ah_step c') = ah_ones c'"
    "ah_left (ah_step c') = ah_left c'"
    "ah_right (ah_step c') = ah_right c'"
    "ah_control (ah_step c') = ah_control c'"
  using assms observed_port_components[of c']
  by (simp_all add: literal_terminal_admitted_def ah_step_def ah_read_def)


text \<open>The clock and displacement formulas are now consequences of the
literal port grammar, including the corrected even suffix PA1 run of length
one.  The executable literal-replay predicate checks every advertised port
against the actual six-state table; an admitted word therefore has the proved
physical left/right clock and head displacement, and terminal admission reaches the exact F/0
boundary.  The remaining refinement obligation is spatial: prove by induction on
the tape intervals of A(a,b) that each advertised run reads its port symbol,
and that a sweep maps the corresponding interval shape to the next shape.
This theory does not assume that admission fact.\<close>

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms word_effect_append run_same_port_composes one_sweep_effect
      repeated_sweep_effect suffix_effects macro_grammar_clock_roofs
      literal_table_has_port_move expand_word_length expand_word_shift
      literal_table_has_directional_clock literal_replay_head
      literal_replay_directional_clock admitted_literal_macro_has_length_and_shift
      admitted_literal_macro_has_physical_clock
      terminal_admission_reaches_exact_halt right_mark_run_admitted
      left_C1_mark_run_admitted startup_section_invariant section_entry_ports
      section_initial_sweep section_marks_left_of_head section_observes_E0
      non_E0_port_is_not_section intermediate_sweep_is_not_section
      literal_east_turn literal_north_turn literal_west_turn literal_replay_append
      sweep_east_mark_run literal_replay_is_physical_run
      literal_replay_has_no_early_halt admitted_word_has_no_early_halt_port
      terminal_admission_preserves_exact_boundary}) then ()
    else error "Antihydra macro grammar proof depends on an oracle";
\<close>

end
