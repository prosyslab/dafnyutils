include "../../../core/Decimal.dfy"

// The times that a long listing shows, in the UTC time zone and the C locale.
module LsTime {
  import Decimal

  // The time styles: the default of the C locale, full-iso, long-iso, iso and "+%s".
  datatype TimeForm = LocaleForm | FullIsoForm | LongIsoForm | IsoForm | EpochForm

  datatype Civil = Civil(year: int, month: int, day: int, hour: int, minute: int, second: int)

  // Number of Gregorian days before March 1 of a proleptic year, up to a constant.
  opaque function MarchYearStart(year: int): int
  {
    365 * year + year / 4 - year / 100 + year / 400
  }

  function Leap(year: int): bool
  {
    year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
  }

  function MarchMonthStart(month: int): int
  {
    (153 * month + 2) / 5
  }

  function MonthLength(year: int, month: int): int
  {
    if month == 2 then (if Leap(year) then 29 else 28)
    else if month in {4, 6, 9, 11} then 30 else 31
  }

  // `civil` is the date and time of day of `seconds` after 1970-01-01 00:00:00.
  predicate Calendar(seconds: int, civil: Civil)
  {
    1 <= civil.month <= 12 && 1 <= civil.day <= MonthLength(civil.year, civil.month) &&
    0 <= civil.hour < 24 && 0 <= civil.minute < 60 && 0 <= civil.second < 60 &&
    var marchYear := if civil.month <= 2 then civil.year - 1 else civil.year;
    var marchMonth := if civil.month <= 2 then civil.month + 9 else civil.month - 3;
    seconds / 86400 == MarchYearStart(marchYear) + MarchMonthStart(marchMonth) + civil.day - 1 - 719468 &&
    seconds % 86400 == civil.hour * 3600 + civil.minute * 60 + civil.second
  }

  function Spaces(count: int): string
  {
    seq(if count < 0 then 0 else count, _ => ' ')
  }

  // `text` in a column of `width` characters, to the right or to the left.
  function Right(text: string, width: nat): string
  {
    Spaces(width - |text|) + text
  }

  function Left(text: string, width: nat): string
  {
    text + Spaces(width - |text|)
  }

  // The number with at least `width` digits.
  function Padded(value: int, width: nat): string
  {
    var digits := Decimal.NatText(if value < 0 then 0 else value);
    seq(if width < |digits| then 0 else width - |digits|, _ => '0') + digits
  }

  // %Y: at least four characters, the sign included.
  function YearText(year: int): string
  {
    if year < 0 then "-" + Padded(-year, 3) else Padded(year, 4)
  }

  function MonthName(month: int): string
  {
    var names := map[1 := "Jan", 2 := "Feb", 3 := "Mar", 4 := "Apr", 5 := "May", 6 := "Jun",
                     7 := "Jul", 8 := "Aug", 9 := "Sep", 10 := "Oct", 11 := "Nov", 12 := "Dec"];
    if month in names then names[month] else ""
  }

  // A time of the last six months, which the default and iso styles show with the time of day instead of
  // the year. The clock is read in whole seconds.
  predicate Recent(seconds: int, nanoseconds: int, now: int)
  {
    (now - 15778476 < seconds || (now - 15778476 == seconds && 0 < nanoseconds)) && seconds <= now
  }

  function DateText(civil: Civil): string
  {
    YearText(civil.year) + "-" + Padded(civil.month, 2) + "-" + Padded(civil.day, 2)
  }

  function ClockText(civil: Civil): string
  {
    Padded(civil.hour, 2) + ":" + Padded(civil.minute, 2)
  }

  function CivilText(form: TimeForm, civil: Civil, nanoseconds: int, recent: bool): string
    requires !form.EpochForm?
  {
    var day := Right(Decimal.NatText(if civil.day < 0 then 0 else civil.day), 2);
    match form
    case FullIsoForm =>
      DateText(civil) + " " + ClockText(civil) + ":" + Padded(civil.second, 2) + "." +
      Padded(nanoseconds, 9) + " +0000"
    case LongIsoForm => DateText(civil) + " " + ClockText(civil)
    case IsoForm =>
      if recent then Padded(civil.month, 2) + "-" + Padded(civil.day, 2) + " " + ClockText(civil)
      else DateText(civil) + " "
    case LocaleForm =>
      MonthName(civil.month) + " " + day + (if recent then " " + ClockText(civil) else "  " + YearText(civil.year))
  }

  // The width of the time of 1970-01-01, which GNU gives to a time that it cannot show.
  function ExpectedWidth(form: TimeForm): nat
  {
    match form
    case LocaleForm => 12
    case FullIsoForm => 35
    case LongIsoForm => 16
    case IsoForm => 11
    case EpochForm => 1
  }

  // localtime fails if the year minus 1900 does not fit in 32 bits.
  predicate Representable(year: int)
  {
    -2147481748 <= year <= 2147485547
  }

  // What the time column shows. A date that cannot be represented is shown as its number of seconds.
  ghost predicate TimeShown(form: TimeForm, seconds: int, nanoseconds: int, now: int, text: string)
  {
    if form.EpochForm? then text == Decimal.IntText(seconds)
    else
      exists civil: Civil ::
        Calendar(seconds, civil) &&
        text ==
        if Representable(civil.year) then CivilText(form, civil, nanoseconds, Recent(seconds, nanoseconds, now))
        else Right(Decimal.IntText(seconds), ExpectedWidth(form))
  }
}
