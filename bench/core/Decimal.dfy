// Decimal notation of integers, without padding or a plus sign.
module Decimal {
  function NatText(value: nat): string
  {
    if value < 10 then ["0123456789"[value]] else NatText(value / 10) + ["0123456789"[value % 10]]
  }

  function IntText(value: int): string
  {
    if value < 0 then "-" + NatText(-value) else NatText(value)
  }
}
