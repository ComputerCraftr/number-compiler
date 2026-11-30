(* Independently check the finite source closure used by the dyadic readout. *)
local
  fun require ok message = if ok then () else error message

  fun reverse_decimal (value : IntInf.int) =
    let
      fun loop 0 acc = acc
        | loop n acc = loop (n div 10) (10 * acc + n mod 10)
    in loop value 0 end

  fun orbit 0 _ = []
    | orbit count value = value :: orbit (count - 1) (2 * reverse_decimal value)

  fun low width (value : IntInf.int) =
    if width = 0 then []
    else IntInf.toInt (value mod 10) :: low (width - 1) (value div 10)

  fun threshold digit = if digit >= 5 then 1 else 0

  fun two source shift width =
    let
      val v = Vector.fromList source
      fun digit j = if j < 0 orelse j >= Vector.length v then 0 else Vector.sub (v, j)
      fun first j = (2 * digit (j - 1)) mod 10 + threshold (digit j)
      fun second i = (2 * first (i + shift)) mod 10 + threshold (first (i + shift - 1))
    in List.tabulate (width, second) end

  fun mask digits next shift =
    let
      val pairs = ListPair.zip (digits, List.drop (next, shift))
      fun collect ((left, right), value : IntInf.int) =
        IntInf.fromInt (4 * threshold left + threshold right) + 10 * value
    in List.foldr collect 0 pairs mod 131072 end

  fun quiet word = 1 - threshold (List.hd word)
  fun guard shift word = List.hd word > 0 andalso quiet word = shift

  val rows = Vector.fromList (orbit 338 (1 : IntInf.int))
  fun suffix t width = low width (Vector.sub (rows, t))
  fun phase (entry, expected) =
    let
      val width = 21
      val start = suffix entry width
      val shift = quiet start
      val other = 1 - shift
      val reference = Vector.tabulate (12, fn block =>
        let val t = entry + 4 * block
        in mask (suffix t width) (suffix (t + 2) (width + other)) other end)

      fun follow block word (digit, (seen, pending)) =
        let
          val next = two (word @ [digit]) shift (width + other)
          val _ = require (guard other next andalso
            mask word next other = Vector.sub (reference, block))
            "2rev10 paired guard or modular correction failed"
          val state = ((block + 1) mod 12, two next other width)
        in
          if List.exists (fn previous => previous = state) seen then (seen, pending)
          else
            (require (length seen < expected) "2rev10 suffix graph exceeded its bound";
             (state :: seen, state :: pending))
        end

      fun close [] seen = require (length seen = expected) "2rev10 suffix graph changed"
        | close ((block, word) :: pending) seen =
            let
              val _ = require (guard shift word) "2rev10 phase guard failed"
              val (visited, queue) = List.foldl (follow block word) (seen, pending) (0 upto 9)
            in close queue visited end
    in close [(0, start)] [(0, start)] end

  fun residue modulus tick = Vector.sub (rows, tick) mod modulus
  fun phase_residue t = residue 262144 (240 + t mod 48)

  val _ = List.app phase [(240, 78), (241, 38), (242, 63), (243, 46)]
  val _ = require (List.all (fn t => residue 262144 t = phase_residue (t - 240)) (240 upto 337))
    "2rev10 source prefix disagrees with its residue phase"
  val _ = require (List.all (fn divisor =>
    List.exists (fn t => phase_residue t <> phase_residue (t + divisor)) (0 upto 47))
      [1, 2, 3, 4, 6, 8, 12, 16, 24]) "2rev10 residue period is not primitive"
  val phase_at_query = IntInf.toInt ((IntInf.pow (10, 100) + 23 - 240) mod 48)
  val _ = require (phase_residue phase_at_query = 60412) "2rev10 astronomical residue changed"
  val _ = require (residue 524288 240 = 225440 andalso residue 524288 288 = 487584)
    "2rev10 precision-19 counterexample changed"
in
end
