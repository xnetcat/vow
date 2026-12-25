// swiftc main.swift -import-objc-header series.h libseries.a
import Foundation

var s = series_new("speed", 5)
for i in 1...4 { s = series_add(s, 2.5 * Double(i)) }
let report = series_report(s, nil)!
print(String(cString: report))
print(String(format: "mean %.2f", series_mean(s)))
free(report)
series_drop(s)
