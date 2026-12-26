f = open("/dev/null", "w")
f.close()
f.write("late\n")
print("written")
